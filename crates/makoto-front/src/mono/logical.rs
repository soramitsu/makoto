//! Logical items use dense provisional IDs as they are discovered. Once the
//! worklist is closed, put instances at their template's declaration in name
//! order (ch. 03 §6.1) and relocate every reference, including proof hints.
use super::{Env, Template};
use makoto_core::*;

pub(super) fn finalize(env: &Env, p: &mut Program) {
    if env.mono.spec_templates.is_empty() && env.mono.lemma_templates.is_empty() {
        return;
    }
    let spec_sources = env
        .spec_fns
        .iter()
        .enumerate()
        .filter(|(i, _)| !env.spec_template(*i))
        .map(
            |(i, f)| match f.src.instance.map(|k| env.mono.instances[k].source) {
                Some(Template::Spec(source)) => source,
                None => i,
                _ => unreachable!("specification instance"),
            },
        );
    let lemma_sources = env
        .lemmas
        .iter()
        .enumerate()
        .filter(|(i, _)| !env.lemma_template(*i))
        .map(
            |(i, l)| match l.src.instance.map(|k| env.mono.instances[k].source) {
                Some(Template::Lemma(source)) => source,
                None => i,
                _ => unreachable!("lemma instance"),
            },
        );
    let ids = Ids {
        specs: reorder(&mut p.spec_fns, spec_sources, |f| &f.name),
        lemmas: reorder(&mut p.lemmas, lemma_sources, |l| &l.name),
    };
    for t in &mut p.types {
        if let TypeDef::Refine(r) = t {
            ids.spec(&mut r.pred);
        }
    }
    for c in &mut p.consts {
        ids.spec(&mut c.value);
    }
    for f in &mut p.spec_fns {
        ids.clauses(&mut f.requires);
        ids.specs(&mut f.decreases);
        ids.spec(&mut f.body);
    }
    for l in &mut p.lemmas {
        ids.clauses(&mut l.requires);
        ids.clauses(&mut l.ensures);
        ids.specs(&mut l.decreases);
        if let Some(body) = &mut l.body {
            ids.steps(body);
        }
    }
    for f in &mut p.fns {
        ids.clauses(&mut f.requires);
        ids.clauses(&mut f.ensures);
        ids.specs(&mut f.decreases);
        if let Some(contract) = &mut f.trait_contract {
            ids.clauses(&mut contract.requires);
            ids.clauses(&mut contract.ensures);
        }
        if let Some(body) = &mut f.body {
            ids.block(body);
        }
    }
    for e in &mut p.examples {
        for a in &mut e.args {
            ids.spec(&mut a.before);
            if let Some(after) = &mut a.after {
                ids.spec(after);
            }
        }
        if let Some(outcome) = &mut e.outcome {
            ids.spec(outcome);
        }
    }
}

fn reorder<T>(
    table: &mut Vec<T>,
    sources: impl Iterator<Item = usize>,
    name: fn(&T) -> &QName,
) -> Vec<u32> {
    let mut ids = vec![0; table.len()];
    let origins: Vec<_> = sources.collect();
    assert_eq!(origins.len(), table.len());
    let mut items: Vec<_> = table.drain(..).enumerate().collect();
    items.sort_by(|(i, a), (j, b)| (origins[*i], &name(a).name).cmp(&(origins[*j], &name(b).name)));
    for (i, item) in items {
        ids[i] = table.len() as u32;
        table.push(item);
    }
    ids
}

struct Ids {
    specs: Vec<u32>,
    lemmas: Vec<u32>,
}

impl Ids {
    fn clauses(&self, clauses: &mut [Clause]) {
        for c in clauses {
            self.spec(&mut c.prop);
        }
    }

    fn specs(&self, exprs: &mut [Spec]) {
        for e in exprs {
            self.spec(e);
        }
    }

    fn binders(&self, binders: &mut [Binder]) {
        for b in binders {
            if let Some(range) = &mut b.range {
                self.spec(&mut range.0);
                self.spec(&mut range.1);
            }
        }
    }

    fn spec(&self, e: &mut Spec) {
        use SpecKind::*;
        match &mut e.kind {
            Local(_) | Bound(_) | SelfValue | Result | Int(_) | Bool(_) | Unit | IntMin(_)
            | IntMax(_) | SeqEmpty | None | MapEmpty | SetEmpty => {}
            Old(a)
            | Lift(a)
            | Coerce(a)
            | Not(a)
            | Neg(a)
            | Field(a, _)
            | View(a)
            | SeqLen(a)
            | Repeat(a, _)
            | Some(a)
            | MapDom(a)
            | SetLen(a)
            | Tag(a)
            | Capacity(a) => self.spec(a),
            Binary(_, a, b)
            | SeqIndex(a, b)
            | SeqPush(a, b)
            | SeqConcat(a, b)
            | MapRemove(a, b)
            | MapGet(a, b)
            | SetInsert(a, b)
            | SetRemove(a, b)
            | SetContains(a, b)
            | Let(_, a, b) => {
                self.spec(a);
                self.spec(b);
            }
            SeqUpdate(a, b, c) | SeqSubrange(a, b, c) | If(a, b, c) | MapInsert(a, b, c) => {
                self.spec(a);
                self.spec(b);
                self.spec(c);
            }
            Machine(_, _, xs) | BigBits(_, xs) | SeqLit(xs) | Struct(_, xs) | Array(xs) | Variant(_, _, xs) => {
                self.specs(xs)
            }
            Call(f, xs) => {
                *f = SpecFnId(self.specs[f.index()]);
                self.specs(xs);
            }
            Match(scrut, arms) => {
                self.spec(scrut);
                for arm in arms {
                    self.spec(&mut arm.body);
                }
            }
            Forall(bs, body) | Exists(bs, body) => {
                self.binders(bs);
                self.spec(body);
            }
        }
    }

    fn steps(&self, steps: &mut [GhostStmt]) {
        for s in steps {
            self.ghost(&mut s.kind);
        }
    }

    fn ghost(&self, g: &mut GhostKind) {
        use GhostKind::*;
        match g {
            Assert { prop, hint } => {
                self.spec(prop);
                if let Hint::Unfold(targets) = hint {
                    for f in targets {
                        *f = SpecFnId(self.specs[f.index()]);
                    }
                }
            }
            AssertBy { prop, steps } => {
                self.spec(prop);
                self.steps(steps);
            }
            AssertForall {
                binders,
                guard,
                prop,
                steps,
            } => {
                self.binders(binders);
                if let Some(cond) = guard {
                    self.spec(cond);
                }
                self.spec(prop);
                self.steps(steps);
            }
            Assume { prop } | Let { value: prop, .. } => self.spec(prop),
            LemmaCall { lemma, args } => {
                *lemma = LemmaId(self.lemmas[lemma.index()]);
                self.specs(args);
            }
            If {
                cond,
                then_steps,
                else_steps,
            } => {
                self.spec(cond);
                self.steps(then_steps);
                self.steps(else_steps);
            }
            Match { scrutinee, arms } => {
                self.spec(scrutinee);
                for arm in arms {
                    self.steps(&mut arm.steps);
                }
            }
        }
    }

    fn block(&self, body: &mut Block) {
        use StmtKind::*;
        for s in body {
            match &mut s.kind {
                Call { ghost_args, .. } => self.specs(ghost_args),
                Ghost(g) => self.ghost(g),
                If {
                    then_block,
                    else_block,
                    ..
                } => {
                    self.block(then_block);
                    self.block(else_block);
                }
                Switch { arms, .. } => {
                    for arm in arms {
                        self.block(&mut arm.body);
                    }
                }
                While {
                    head,
                    invariants,
                    decreases,
                    body,
                    ..
                } => {
                    self.block(head);
                    self.clauses(invariants);
                    self.specs(decreases);
                    self.block(body);
                }
                Let { .. }
                | BoundsCheck { .. }
                | Assign { .. }
                | Return { .. }
                | Unreachable
                | Break { .. }
                | Continue { .. }
                | VariantCheck { .. }
                | RangeCheck { .. }
                | Drop { .. }
                | Spawn { .. }
                | WithLock { .. } => {}
            }
        }
    }
}
