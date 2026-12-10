//! Keep observations of a list-valued record field without materializing
//! the owner's entire record or its unobserved suffix.
use super::*;
use crate::term::{app, seq_get, seq_len};

impl Known<'_> {
    fn field_list(&mut self, owner: Bid, path: &[String]) -> Option<Bid> {
        let key = (owner, path.to_vec());
        if let Some(&id) = self.projected_lists.get(&key) {
            return Some(id);
        }
        let defs = self.schemas?;
        let mut ty = *self.outer.get(&owner)?;
        for name in path {
            ty = &defs
                .datatypes()
                .fields(ty)?
                .iter()
                .find(|(k, _)| k == name)?
                .1;
        }
        if !matches!(ty, Carrier::List(_)) || self.projected_lists.len() >= 192 {
            return None;
        }
        let id = Bv::new("list_field").id;
        self.outer.insert(id, ty);
        self.projected_lists.insert(key, id);
        Some(id)
    }

    pub(super) fn projected_observation(&mut self, f: &Term, args: &[Term]) -> Option<Term> {
        let (base, tail) = args.split_first()?;
        if !matches!(base, Term::Proj(..))
            || !matches!(
                (f, tail.len()),
                (Term::Const("Makoto.Seq.len"), 0)
                    | (Term::Const("Makoto.Seq.get"), 1)
                    | (Term::Const("Makoto.Seq.subrange"), 2)
            )
        {
            return None;
        }
        let (owner, path) = self.projection(base)?;
        let field = self.field_list(owner, &path)?;
        let mut xs = vec![Term::Var(field)];
        xs.extend_from_slice(tail);
        Some(app(f.clone(), xs))
    }

    pub(super) fn transfer_projected_lists(
        &mut self,
        a: &Term,
        b: &Term,
        ev: &mut Eval,
        depth: usize,
    ) {
        let (Term::Var(a), Term::Var(b)) = (a, b) else {
            return;
        };
        let (a, b) = (self.root(*a), self.root(*b));
        if a == b
            || !matches!(self.outer.get(&a), Some(Carrier::Named { .. }))
            || self.outer.get(&a) != self.outer.get(&b)
        {
            return;
        }
        let paths: BTreeSet<_> = self
            .projected_lists
            .keys()
            .filter(|(id, _)| *id == a || *id == b)
            .map(|(_, path)| path.clone())
            .collect();
        for path in paths {
            let (Some(x), Some(y)) = (self.field_list(a, &path), self.field_list(b, &path)) else {
                continue;
            };
            for (from, to) in [(x, y), (y, x)] {
                if let Some(v) = self.env.get(&from).cloned() {
                    self.assign(to, v);
                }
                if let Some(&n) = self.lengths.get(&from) {
                    self.value_at(&seq_len(Term::Var(to)), V::Int(n as i128), ev, depth + 1);
                }
                let cells: Vec<_> = self
                    .cells
                    .range((from, 0)..=(from, usize::MAX))
                    .map(|((_, i), v)| (*i, v.clone()))
                    .collect();
                for (i, v) in cells {
                    self.value_at(&seq_get(Term::Var(to), int(i)), v, ev, depth + 1);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term::{eq, imp};
    use crate::{GoalBinder, Hyp};
    use makoto_core::{FieldDef, Program, QName, StructDef, Ty, TypeDef};

    #[test]
    fn a_selected_record_equality_transports_the_observed_prefix_only() {
        let name = QName {
            module: "text".into(),
            name: "Buffer".into(),
        };
        let program = Program {
            package: "field_test".into(),
            files: vec![],
            consts: vec![],
            spec_fns: vec![],
            lemmas: vec![],
            fns: vec![],
            examples: vec![],
            entry: None,
            types: vec![TypeDef::Struct(StructDef {
                name: name.clone(),
                fields: vec![FieldDef {
                    name: "bytes".into(),
                    ty: Ty::Array(Box::new(Ty::Int(makoto_core::IntTy::U8)), 65_535),
                }],
                copy: false,
                linear: false,
                origin: None,
                span: makoto_base::Span::DUMMY,
            })],
        };
        let defs = crate::DefinitionBodies::from_program(&program).unwrap();
        let ty = Carrier::Named {
            module: name.module,
            name: name.name,
        };
        let a = Bv::new("before");
        let b = Bv::new("after");
        let flag = Bv::new("assigned");
        let bytes = |v: &Bv| Term::Proj(Box::new(v.var()), "f_bytes".into());
        let slice = |v: &Bv| {
            app(
                Term::Const("Makoto.Seq.subrange"),
                vec![bytes(v), int(0), int(2)],
            )
        };
        for (selected, index, expected, accepted) in [
            (true, 1, 169, true),
            (true, 1, 168, false),
            (false, 1, 169, false),
            (true, 2, 0, false),
        ] {
            let guard = eq(flag.var(), Term::BTrue);
            let mut g = Goal {
                binders: [(&a, ty.clone()), (&b, ty.clone()), (&flag, Carrier::Bool)]
                    .into_iter()
                    .map(|(x, carrier)| GoalBinder {
                        bv: x.clone(),
                        carrier,
                        source: String::new(),
                    })
                    .collect(),
                hyps: [
                    eq(seq_len(bytes(&a)), int(65_535)),
                    eq(
                        slice(&a),
                        Term::ListLit(Carrier::Int, vec![int(195), int(169)]),
                    ),
                    eq(
                        flag.var(),
                        if selected { Term::BTrue } else { Term::BFalse },
                    ),
                    imp(guard, eq(a.var(), b.var())),
                ]
                .into_iter()
                .map(|term| Hyp {
                    term,
                    origin: String::new(),
                })
                .collect(),
                claim: eq(seq_get(bytes(&b), int(index)), int(expected)),
            };
            defs.evaluate_encodings(&mut g);
            assert_eq!(
                g.claim == Term::True,
                accepted,
                "selected {selected}, index {index}"
            );
        }
    }
}
