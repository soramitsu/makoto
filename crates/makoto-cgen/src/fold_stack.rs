//! Native lowering for total scalar folds over borrowed records.
//!
//! A self-call saves its live continuation and jumps back to the entry.
//! Each suspended record is a pointer into the shared input tree. Scalar
//! locals cannot point into the frame array, so growing it cannot invalidate
//! a loan. The same Core statements run in the same order in both modes.
use super::{Code, GenResult, Layout};
use makoto_core::*;
use std::collections::{BTreeMap, BTreeSet};

type Live = BTreeSet<LocalId>;

pub(super) struct Plan {
    resumes: BTreeMap<Site, Live>,
}

impl Plan {
    pub(super) fn analyze(id: FnId, f: &Func, body: &[Stmt]) -> Option<Self> {
        let [record, fuel] = f.params.as_slice() else {
            return None;
        };
        if !matches!(f.ret, Ty::Int(_) | Ty::Bool)
            || f.partial
            || f.decreases.is_empty()
            || !f.effects.is_empty()
            || record.mode != ParamMode::Ref
            || record.local != LocalId(0)
            || fuel.mode != ParamMode::Value
            || fuel.local != LocalId(1)
            || !matches!(f.locals.first()?.ty, Ty::Struct(_))
            || f.locals.get(1)?.ty != Ty::Int(IntTy::U64)
            || f.locals
                .iter()
                .skip(2)
                .any(|local| !local.ghost && !matches!(local.ty, Ty::Int(_) | Ty::Bool))
        {
            return None;
        }
        let mut plan = Self {
            resumes: BTreeMap::new(),
        };
        plan.scan(id, body, Live::new())?;
        (!plan.resumes.is_empty()).then_some(plan)
    }

    // Backwards liveness over a loop-free body. Record the live set after
    // the call, excluding its destination. The result arrives on resumption.
    fn scan(&mut self, id: FnId, body: &[Stmt], mut live: Live) -> Option<Live> {
        for s in body.iter().rev() {
            match &s.kind {
                StmtKind::Let { dst, .. } => {
                    live.remove(dst);
                }
                StmtKind::Return { value: Some(_) } => live.clear(),
                StmtKind::If {
                    then_block,
                    else_block,
                    ..
                } => {
                    let mut left = self.scan(id, then_block, live.clone())?;
                    left.extend(self.scan(id, else_block, live)?);
                    live = left;
                }
                StmtKind::Switch { arms, .. } => {
                    let mut all = Live::new();
                    for arm in arms {
                        all.extend(self.scan(id, &arm.body, live.clone())?);
                    }
                    live = all;
                }
                StmtKind::Call {
                    dst: Some(dst),
                    callee: Callee::Fn(target),
                    args,
                    ..
                } if *target == id => {
                    let [Arg::Shared(place), Arg::Value(_)] = args.as_slice() else {
                        return None;
                    };
                    if place.local != LocalId(0)
                        || !matches!(
                            place.proj.as_slice(),
                            [
                                Proj::Field(_),
                                Proj::Variant(1),
                                Proj::Field(0),
                                Proj::Deref
                            ]
                        )
                    {
                        return None;
                    }
                    live.remove(dst);
                    if self.resumes.insert(s.site, live.clone()).is_some() {
                        return None;
                    }
                }
                StmtKind::VariantCheck { .. } | StmtKind::Ghost(_) => {}
                _ => return None,
            }
            crate::walk::inputs(s, |slot, _| {
                live.insert(slot);
            });
        }
        Some(live)
    }

    pub(super) fn begin(
        &self,
        code: &mut Code,
        layout: &mut Layout<'_>,
        f: &Func,
    ) -> GenResult<()> {
        code.line("/* Explicit continuation stack for a borrowed tree fold. */");
        let mut fields = vec!["uint32_t site;".to_owned()];
        let saved: Live = self.resumes.values().flatten().copied().collect();
        for slot in saved {
            let local = &f.locals[slot.index()];
            let ty = layout.name(&local.ty, local.span)?;
            let pointer = if slot == LocalId(0) { "*" } else { "" };
            fields.push(format!("{ty} {pointer}v{};", slot.0));
        }
        code.line(format!(
            "struct mk_fold_frame {{ {} }} mk_local[32], *mk_stack = mk_local;",
            fields.join(" ")
        ));
        // No relocation on growth. The first 32 frames never allocate.
        code.line("struct mk_page { struct mk_page *prev; struct mk_fold_frame frames[256]; } *mk_page = NULL;");
        code.line("size_t mk_depth = 0;");
        let result = layout.name(&f.ret, f.span)?;
        code.line(format!("{result} mk_result;"));
        code.line("mk_descend: ;");
        Ok(())
    }

    pub(super) fn suspend(&self, code: &mut Code, site: Site, actuals: &[String], result: &str) {
        code.begin("if (mk_depth == (mk_page ? 256 : 32))");
        code.line("struct mk_page *next = calloc(1, sizeof(*next));");
        code.line("if (!next) exit(EXIT_FAILURE);");
        code.line("next->prev = mk_page;");
        code.line("mk_page = next;");
        code.line("mk_stack = next->frames;");
        code.line("mk_depth = 0;");
        code.end();
        code.line(format!("mk_stack[mk_depth].site = {};", site.0));
        for local in &self.resumes[&site] {
            code.line(format!("mk_stack[mk_depth].v{0} = v{0};", local.0));
        }
        code.line("++mk_depth;");
        // Argument two is a scalar operand (literal or slot). Argument one
        // is a field path rooted in v0, independent of the scalar slot v1.
        code.line(format!("v1 = {};", actuals[1]));
        code.line(format!("v0 = {};", actuals[0]));
        code.line("goto mk_descend;");
        code.line(format!("mk_resume{}: {result} = mk_result;", site.0));
    }

    pub(super) fn finish(&self, code: &mut Code) {
        code.line("mk_ascend: ;");
        code.begin("if (!mk_depth)");
        code.line("if (!mk_page) return mk_result;");
        code.line("struct mk_page *old = mk_page;");
        code.line("mk_page = old->prev;");
        code.line("free(old);");
        code.line("mk_stack = mk_page ? mk_page->frames : mk_local;");
        code.line("mk_depth = mk_page ? 256 : 32;");
        code.end();
        code.line("--mk_depth;");
        code.begin("switch (mk_stack[mk_depth].site)");
        for (site, live) in &self.resumes {
            code.line(format!("case {}:", site.0));
            for local in live {
                code.line(format!("    v{0} = mk_stack[mk_depth].v{0};", local.0));
            }
            code.line(format!("    goto mk_resume{};", site.0));
        }
        code.line("default: exit(EXIT_FAILURE);");
        code.end();
    }
}
