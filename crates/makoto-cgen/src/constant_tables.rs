//! Immutable, non-escaping fixed integer arrays can share one static initializer.
use crate::{
    bad_core, integer, layout::Layout, predicate_reuse::immutable_producers, walk, GenResult,
};
use makoto_base::Span;
use makoto_core::*;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

// A few scalar immediates are cheaper to leave to the native optimizer.
const MIN_BYTES: u64 = 32;

#[derive(Default)]
pub(crate) struct Bindings(BTreeMap<LocalId, usize>);

impl Bindings {
    pub(crate) fn name(&self, id: LocalId) -> Option<String> {
        self.0.get(&id).map(|n| format!("mk_table{n}"))
    }

    pub(crate) fn contains(&self, id: LocalId) -> bool {
        self.0.contains_key(&id)
    }
}

#[derive(Default)]
pub(crate) struct Pool(BTreeMap<(IntTy, Vec<i128>), usize>);

fn element(ty: &Ty) -> Option<IntTy> {
    let Ty::Array(e, n) = ty else { return None };
    let Ty::Int(t) = **e else { return None };
    (u64::from(*n) * u64::from(t.bits() / 8) >= MIN_BYTES).then_some(t)
}

impl Pool {
    pub(crate) fn bind(&mut self, f: &Func) -> Bindings {
        let mut bindings = Bindings::default();
        let Some(body) = &f.body else { return bindings };
        if !f
            .locals
            .iter()
            .skip(f.params.len())
            .any(|l| !l.ghost && !l.mutable && element(&l.ty).is_some())
        {
            return bindings;
        }
        let mut candidates = BTreeMap::new();
        for (id, def) in immutable_producers(f, body) {
            let Some(Rvalue::Array(values)) = def else {
                continue;
            };
            let Some(t) = element(&f.locals[id.index()].ty) else {
                continue;
            };
            if id.index() >= f.params.len()
                && values
                    .iter()
                    .all(|v| matches!(v, Operand::Const(ConstVal::Int { ty, .. }) if *ty == t))
            {
                candidates.insert(id, (t, values));
            }
        }
        if candidates.is_empty() {
            return bindings;
        }

        // Count only genuine element reads; a bare len or check needs no object.
        // All other uses, even a shared loan or a whole-array copy, retain the
        // ordinary private slot and its address space.
        let mut read = BTreeSet::new();
        walk::walk(body, &mut |stmt, _| {
            let allowed = match &stmt.kind {
                StmtKind::BoundsCheck { place: p, .. }
                | StmtKind::Let {
                    rv: Rvalue::Len(p), ..
                } if p.proj.is_empty() => Some(p.local),
                StmtKind::Let {
                    rv: Rvalue::Load(p),
                    ..
                } if matches!(p.proj.as_slice(), [Proj::Index(_)]) => {
                    if candidates.contains_key(&p.local) {
                        read.insert(p.local);
                    }
                    Some(p.local)
                }
                _ => None,
            };
            walk::inputs(stmt, |id, _| {
                if Some(id) != allowed {
                    candidates.remove(&id);
                }
            });
            Some(())
        });

        for (id, (ty, values)) in candidates {
            if !read.contains(&id) {
                continue;
            }
            let data = values
                .iter()
                .map(|v| {
                    let Operand::Const(c) = v else { return None };
                    Some(c.as_int()?.0)
                })
                .collect::<Option<Vec<_>>>();
            if let Some(data) = data {
                let next = self.0.len();
                let slot = self.0.entry((ty, data)).or_insert(next);
                bindings.0.insert(id, *slot);
            }
        }
        bindings
    }

    pub(crate) fn declarations(&self, layout: &mut Layout<'_>) -> GenResult<String> {
        let mut out = String::new();
        for ((ty, data), number) in &self.0 {
            let array = Ty::Array(Box::new(Ty::Int(*ty)), data.len() as u32);
            let name = layout.name(&array, Span::DUMMY)?;
            write!(out, "static const {name} mk_table{number} = {{ .data = {{")
                .expect("String write");
            for (i, n) in data.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                // Keep even long lookup tables within C's logical-line limits.
                if i % 8 == 0 {
                    out.push_str("\n   ");
                }
                let val = integer::literal(*ty, &n.to_string())
                    .ok_or_else(|| bad_core(Span::DUMMY, "invalid table element"))?;
                write!(out, " {val}").expect("String write");
            }
            out.push_str("\n} };\n");
        }
        Ok(out)
    }
}
