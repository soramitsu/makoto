//! Materialize a closed example owner using the checked heap operation.

use super::*;

impl Gen<'_> {
    pub(super) fn boxed(
        &mut self,
        out: &mut Block,
        elem: &Ty,
        value: &Value,
        mutable: bool,
    ) -> Result<LocalId, String> {
        let payload = self.value(out, value, elem, false)?;
        let ty = Ty::Box(Box::new(elem.clone()));
        let allocated = self.local(Ty::Option(Box::new(ty.clone())), false);
        out.push(b::call(
            Some(allocated),
            self.heap(HeapOp::BoxTryNew, elem)?,
            vec![Arg::Value(self.consume(payload))],
        ));
        // Match by move, exactly as for the source Option ? operator.
        // A failed allocation is a setup fault before calling the user.
        let owner = self.local(ty, mutable);
        out.push(stmt(StmtKind::Switch {
            scrutinee: Operand::Move(allocated),
            arms: vec![
                SwitchArm {
                    pattern: Pattern::Bind {
                        variant: 1,
                        binds: vec![Some(owner)],
                    },
                    body: Vec::new(),
                },
                SwitchArm {
                    pattern: Pattern::None,
                    body: vec![b::unreachable()],
                },
            ],
        }));
        Ok(owner)
    }

    pub(super) fn observe_box(
        &mut self,
        out: &mut Block,
        mut place: Place,
        elem: &Ty,
    ) -> Result<(), String> {
        // A recursive list's static type alone would expand without end.
        // Only emit a projection if some observed output reaches a Box at
        // this path. The checked code still reads every tag, length and
        // value independently. Reaching a deeper owner is a disagreement.
        let run = self.observed.ok_or("missing output shape for a Box")?;
        let reaches = |value: &Value| box_at(value, &place.proj);
        if matches!(&run.outcome, Outcome::Returned(v) if reaches(v))
            || run.referents.iter().flatten().any(reaches)
        {
            place.proj.push(Proj::Deref);
            self.observe(out, place, elem)
        } else {
            // This token cannot occur in a canonical value. Preserve all
            // subsequent output and normal owner cleanup on disagreement.
            self.text(out, "<unexpected-box>");
            Ok(())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use makoto_front::{check_linked_package_as, LanguageProfile, Options};
    use makoto_interp::{AllocFailure, Interpreter};

    fn history() -> Program {
        let files: &[(&str, &[u8])] = &[
            ("src/main.mkt", b"mod history; fn main() {}"),
            (
                "src/history.mkt",
                br#"
                pub fn keep(n: Box<Node>, b: &mut Box<u8>) -> Box<Node> {
                    print_str("called");
                    *b = 8;
                    n
                }
            "#,
            ),
            (
                "src/history.spec.mkt",
                br#"
                pub struct Node { key: u8, rest: Option<Box<Node>> }
                    invariant |n| match n.rest {
                        Some(previous) => previous.key < n.key,
                        None => true,
                    }
                pub fn keep(n: Box<Node>, b: &mut Box<u8>) -> Box<Node>
                    uses io
                    ensures result.key == n.key;
                example keep(Node { key: 7, rest: Some(Node { key: 3, rest: None }) }, 1 => 8)
                    == Node { key: 7, rest: Some(Node { key: 3, rest: None }) };
            "#,
            ),
        ];
        check_linked_package_as(LanguageProfile::V0_2, files, &Options::default(), &[])
            .unwrap()
            .program
    }

    fn suite(short: bool) -> (Program, FnId) {
        let mut p = history();
        let mut reports = Interpreter::new(&p)
            .unwrap()
            .run_examples(&mut Vec::new())
            .unwrap();
        let report = reports.examples.pop().unwrap();
        assert!(report.passed(), "{report:?}");
        let mut run = report.run.unwrap();
        if short {
            let Outcome::Returned(Value::Box(node)) = &mut run.outcome else {
                panic!()
            };
            let Value::Struct(_, fields) = node.as_mut() else {
                panic!()
            };
            fields[1] = Value::Option(None);
        }
        let ex = p.examples[0].clone();
        let (case, observed) =
            observed_example_harness(&mut p, &ex, &report.inputs, Some(&run)).unwrap();
        assert_eq!(observed, [1]);
        let ids = insert_cases(&mut p, vec![case]);
        makoto_validate::validate(&p).unwrap();
        makoto_cgen::emit_test_suite(&p, &ids).unwrap();
        (p, ids[0])
    }

    #[test]
    fn boxes_move_once_and_each_failed_allocation_stops_before_the_user_call() {
        let (p, case) = suite(false);
        let run = Interpreter::new(&p)
            .unwrap()
            .run_function(case, &[], &[], &mut Vec::new())
            .unwrap();
        assert_eq!(run.outcome, Outcome::Returned(Value::Unit));
        assert_eq!(
            run.output,
            b"called\n#makoto-observations result={7,Some({3,None})} ref0=8"
        );
        assert!(run.conformance.is_empty());
        assert_eq!(run.allocations, 3);
        assert_eq!(
            p.fns
                .iter()
                .filter(|f| f.intrinsic == Some(Intrinsic::Heap(HeapOp::BoxTryNew)))
                .count(),
            2
        );
        for n in 0..run.allocations {
            let failed = Interpreter::new(&p)
                .unwrap()
                .with_alloc_failure(AllocFailure::At(n))
                .run_function(case, &[], &[], &mut Vec::new())
                .unwrap();
            let Outcome::Fault(f) = failed.outcome else {
                panic!("missed allocation failure {n}")
            };
            assert_eq!(f.item, p.func(case).name);
            assert_eq!(f.class.name(), "unreachable");
            assert!(failed.output.is_empty());
        }
    }

    #[test]
    fn an_unexpected_recursive_tail_cannot_match_a_shorter_result() {
        let (p, case) = suite(true);
        let run = Interpreter::new(&p)
            .unwrap()
            .run_function(case, &[], &[], &mut Vec::new())
            .unwrap();
        assert_eq!(run.outcome, Outcome::Returned(Value::Unit));
        assert_eq!(
            run.output,
            b"called\n#makoto-observations result={7,Some(<unexpected-box>)} ref0=8"
        );
    }
}

/// The emitted loop uses one observation for every sequence element.
/// Its projection is needed when any element has the corresponding owner.
fn box_at(value: &Value, path: &[Proj]) -> bool {
    match (value, path) {
        (Value::Box(_), []) => true,
        (Value::Box(x), [Proj::Deref, rest @ ..]) => box_at(x, rest),
        (Value::Struct(_, xs), [Proj::Field(k), rest @ ..]) => {
            xs.get(*k as usize).is_some_and(|x| box_at(x, rest))
        }
        (Value::Option(Some(x)), [Proj::Variant(1), Proj::Field(0), rest @ ..]) => box_at(x, rest),
        (Value::Variant(_, k, xs), [Proj::Variant(v), Proj::Field(i), rest @ ..]) if k == v => {
            xs.get(*i as usize).is_some_and(|x| box_at(x, rest))
        }
        (Value::Array(xs) | Value::Vec(xs, _), [Proj::Index(_), rest @ ..]) => {
            xs.iter().any(|x| box_at(x, rest))
        }
        _ => false,
    }
}
