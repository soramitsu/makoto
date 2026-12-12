//! Construct a closed example vector before calling the function under test.

use super::*;

impl Gen<'_> {
    /// Reuse the checked program's record whenever it has this specialization.
    /// Missing records are built from the validator's schema only for the
    /// disposable checked suite. No proof clauses or user records are changed.
    pub(super) fn heap(&mut self, op: HeapOp, elem: &Ty) -> Result<FnId, String> {
        let intrinsic = Intrinsic::Heap(op);
        let record = b::intrinsic_record(self.p, intrinsic, std::slice::from_ref(elem))
            .ok_or_else(|| {
                format!(
                    "cannot instantiate {} for {}",
                    op.name(),
                    elem.display(self.p)
                )
            })?;
        self.effects = Effect::union(&self.effects, &record.effects);
        if let Some(i) = self
            .p
            .fns
            .iter()
            .chain(&self.records)
            .position(|f| f.intrinsic == Some(intrinsic) && f.name == record.name)
        {
            return Ok(FnId(i as u32));
        }
        let i = self.p.fns.len() + self.records.len();
        self.records.push(record);
        Ok(FnId(i as u32))
    }

    pub(super) fn vector(
        &mut self,
        out: &mut Block,
        elem: &Ty,
        xs: &[Value],
        mutable: bool,
    ) -> Result<LocalId, String> {
        let ty = Ty::Vec(Box::new(elem.clone()));
        let empty = self.local(ty.clone(), false);
        out.push(b::call(
            Some(empty),
            self.heap(HeapOp::VecNew, elem)?,
            vec![],
        ));
        if xs.is_empty() && !mutable {
            return Ok(empty);
        }
        // Call destinations are immutable temporaries. Move into named,
        // mutable storage before taking the first exclusive loan.
        let v = self.local(ty, true);
        out.push(b::let_(v, Rvalue::Use(Operand::Move(empty))));
        if xs.is_empty() {
            return Ok(v);
        }
        let borrow = || Arg::Mut(Place::local(v));
        // One reserve from capacity zero gives exactly len, as in to_exec.
        // On failure, fault at the harness's own site before any push or
        // user call. A setup fault cannot impersonate a source fault.
        let ok = self.local(Ty::Bool, false);
        out.push(b::call(
            Some(ok),
            self.heap(HeapOp::VecTryReserve, elem)?,
            vec![
                borrow(),
                Arg::Value(b::cint(xs.len() as i128, IntTy::Usize)),
            ],
        ));
        out.push(b::if_(Operand::Copy(ok), vec![], vec![b::unreachable()]));

        if makoto_validate::validate::is_copy(self.p, elem) {
            let extend = self.heap(HeapOp::VecExtendFromSlice, elem)?;
            // Core arrays are limited to 65535 elements. Repeated constants
            // reuse the existing compact array initializer.
            for part in xs.chunks(usize::from(u16::MAX)) {
                let array = Ty::Array(Box::new(elem.clone()), part.len() as u32);
                let src = self.value(out, &Value::Array(part.to_vec()), &array, false)?;
                out.push(b::call(
                    None,
                    extend,
                    vec![borrow(), Arg::Shared(Place::local(src))],
                ));
            }
        } else {
            let push = self.heap(HeapOp::VecPush, elem)?;
            for x in xs {
                let src = self.value(out, x, elem, false)?;
                out.push(b::call(
                    None,
                    push,
                    vec![borrow(), Arg::Value(self.consume(src))],
                ));
            }
        }
        Ok(v)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use makoto_front::{LanguageProfile, Options, check_linked_package_as};
    use makoto_interp::{AllocFailure, Interpreter};

    fn services(files: &[(&str, &[u8])]) -> Program {
        check_linked_package_as(
            LanguageProfile::V0_2,
            files,
            &Options {
                package: "suite".into(),
                granted: None,
            },
            &[],
        )
        .unwrap()
        .program
    }

    fn checked_cases(
        p: &Program,
        reports: &ExamplesReport,
        refs: &[usize],
    ) -> (Program, Vec<FnId>) {
        let mut suite = p.clone();
        let mut cases = Vec::new();
        for report in &reports.examples {
            let ex = &p.examples[report.index];
            let (case, observed) = example_harness(&mut suite, ex, &report.inputs).unwrap();
            assert_eq!(observed, refs);
            cases.push(case);
        }
        let ids = insert_cases(&mut suite, cases);
        makoto_cgen::emit_test_suite(&suite, &ids).unwrap();
        (suite, ids)
    }

    #[test]
    fn router_examples_observe_the_active_result_and_construct_borrowed_paths() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/0.2/router");
        let p = services(&[
            (
                "src/main.mkt",
                &std::fs::read(root.join("src/main.mkt")).unwrap(),
            ),
            (
                "src/router.mkt",
                &std::fs::read(root.join("src/router.mkt")).unwrap(),
            ),
            (
                "src/router.spec.mkt",
                &std::fs::read(root.join("src/router.spec.mkt")).unwrap(),
            ),
        ]);
        let reports = Interpreter::new(&p)
            .unwrap()
            .run_examples(&mut Vec::new())
            .unwrap();
        assert_eq!(reports.examples.len(), 4);
        let (suite, ids) = checked_cases(&p, &reports, &[]);
        let interp = Interpreter::new(&suite).unwrap();
        for (id, report) in ids.into_iter().zip(&reports.examples) {
            let original = report.run.as_ref().unwrap();
            let Outcome::Returned(value) = &original.outcome else {
                panic!("{original:?}")
            };
            let mut expected = original.output.clone();
            expected.extend_from_slice(MARKER);
            expected.extend_from_slice(b" result=");
            render(value, &mut expected);
            let actual = interp.run_function(id, &[], &[], &mut Vec::new()).unwrap();
            assert_eq!(actual.outcome, Outcome::Returned(Value::Unit));
            assert_eq!(actual.output, expected);
        }
    }

    #[test]
    fn owned_elements_move_once_and_reservation_failure_stops_before_the_user_call() {
        let files: &[(&str, &[u8])] = &[
            ("src/main.mkt", b"mod m; fn main() {}"),
            (
                "src/m.mkt",
                br#"
                pub fn keep(v: &mut Vec<Vec<u8>>, tag: Result<Vec<u8>, u8>) -> Result<Vec<u8>, u8> {
                    print_str("called");
                    tag
                }
            "#,
            ),
            (
                "src/m.spec.mkt",
                br#"
                pub fn keep(v: &mut Vec<Vec<u8>>, tag: Result<Vec<u8>, u8>) -> Result<Vec<u8>, u8>
                    uses io
                    ensures result == tag;
                example keep([[1, 2], []] => [[1, 2], []], Ok([9])) == Ok([9]);
                example keep([] => [], Err(6)) == Err(6);
            "#,
            ),
        ];
        let p = services(files);
        let reports = Interpreter::new(&p)
            .unwrap()
            .run_examples(&mut Vec::new())
            .unwrap();
        assert_eq!(reports.examples.len(), 2);
        // The first argument already added vector setup. A missing second
        // argument must not leave uncalled intrinsic records in the suite.
        let first = &reports.examples[0];
        let mut rejected = p.clone();
        let why = example_harness(&mut rejected, &p.examples[first.index], &first.inputs[..1])
            .unwrap_err();
        assert!(why.contains("missing evaluated"));
        assert_eq!(rejected.fns, p.fns);

        let (suite, ids) = checked_cases(&p, &reports, &[0]);
        assert_eq!(suite.func(ids[0]).effects, [Effect::Io, Effect::Alloc]);
        assert_eq!(suite.func(ids[1]).effects, [Effect::Io]);
        let interp = Interpreter::new(&suite).unwrap();
        let ok = interp
            .run_function(ids[0], &[], &[], &mut Vec::new())
            .unwrap();
        assert_eq!(ok.outcome, Outcome::Returned(Value::Unit));
        assert_eq!(ok.allocations, 3);
        assert_eq!(
            ok.output,
            b"called\n#makoto-observations result=v0([9]) ref0=[[1,2],[]]"
        );
        let err = interp
            .run_function(ids[1], &[], &[], &mut Vec::new())
            .unwrap();
        assert_eq!(err.outcome, Outcome::Returned(Value::Unit));
        assert_eq!(err.allocations, 0);
        assert_eq!(
            err.output,
            b"called\n#makoto-observations result=v1(6) ref0=[]"
        );
        for n in 0..ok.allocations {
            let run = Interpreter::new(&suite)
                .unwrap()
                .with_alloc_failure(AllocFailure::At(n))
                .run_function(ids[0], &[], &[], &mut Vec::new())
                .unwrap();
            let Outcome::Fault(f) = run.outcome else {
                panic!("ignored reservation failure {n}")
            };
            assert_eq!(f.item, suite.func(ids[0]).name);
            assert_eq!(f.class.name(), "unreachable");
            assert!(run.output.is_empty());
        }
    }
}
