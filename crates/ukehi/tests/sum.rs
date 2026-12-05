//! Admission is determined by the complete regenerated declaration. Every
//! negative fixture below still passes ordinary Core validation.
mod common;
use makoto_base::Span;
use makoto_core::{Clause, ClauseOrigin, IntTy, SpecBinOp, SpecFn, SpecKind, Ty};
use makoto_validate::build::*;
use ukehi::GuardedSums;

#[test]
fn admits_the_guarded_ledger_sum_and_renamed_equivalents() {
    let mut p = common::ledger_sum();
    let declaration = ukehi::emit(&p, &ukehi::enumerate(&p).unwrap()).unwrap();
    assert_eq!(
        declaration.defs,
        include_str!("golden/ledger_sum/Defs.lean")
    );
    assert!(GuardedSums::from_program(&p)
        .unwrap()
        .contains("ledger", "sum"));
    p.spec_fns[0].name.name = "all_balances".into();
    let sums = GuardedSums::from_program(&common::checked(p)).unwrap();
    assert!(sums.contains("ledger", "all_balances"));
    assert!(!sums.contains("ledger", "sum"));
    assert!(!sums.contains("other", "all_balances"));
}

fn refuse(mutate: impl FnOnce(&mut SpecFn)) {
    let mut p = common::ledger_sum();
    mutate(&mut p.spec_fns[0]);
    let sums = GuardedSums::from_program(&common::checked(p)).unwrap();
    assert!(sums.is_empty());
}

#[test]
fn requires_the_exact_recursive_argument_and_length_measure() {
    use SpecKind::*;
    refuse(|f| {
        let If(_, _, step) = &mut f.body.kind else {
            unreachable!()
        };
        let Binary(_, call, _) = &mut step.kind else {
            unreachable!()
        };
        let Call(_, args) = &mut call.kind else {
            unreachable!()
        };
        let SeqSubrange(s, _, _) = &args[0].kind else {
            unreachable!()
        };
        args[0] = (**s).clone(); // Direct recursion on the same list.
    });
    refuse(|f| {
        let If(_, _, step) = &mut f.body.kind else {
            unreachable!()
        };
        let Binary(_, call, _) = &mut step.kind else {
            unreachable!()
        };
        let Call(_, args) = &mut call.kind else {
            unreachable!()
        };
        let SeqSubrange(s, _, end) = &mut args[0].kind else {
            unreachable!()
        };
        **end = s_len((**s).clone()); // A prefix of the full length.
    });
    refuse(|f| f.decreases = vec![s_int(1)]);
    refuse(|f| f.decreases.push(s_int(0)));
}

#[test]
fn requires_the_empty_test_both_branches_payload_and_domain() {
    use SpecKind::*;
    refuse(|f| {
        let If(test, _, _) = &mut f.body.kind else {
            unreachable!()
        };
        let Binary(op, _, _) = &mut test.kind else {
            unreachable!()
        };
        *op = SpecBinOp::Ne;
    });
    refuse(|f| {
        let If(_, empty, _) = &mut f.body.kind else {
            unreachable!()
        };
        **empty = s_int(1);
    });
    refuse(|f| {
        let If(_, _, step) = &mut f.body.kind else {
            unreachable!()
        };
        let Binary(op, _, _) = &mut step.kind else {
            unreachable!()
        };
        *op = SpecBinOp::Mul;
    });
    refuse(|f| {
        let If(_, _, step) = &mut f.body.kind else {
            unreachable!()
        };
        let Binary(_, call, result) = &mut step.kind else {
            unreachable!()
        };
        **result = (**call).clone(); // A second call hidden in an otherwise well-typed sum.
    });
    refuse(|f| {
        let If(_, _, step) = &mut f.body.kind else {
            unreachable!()
        };
        let Binary(_, _, result) = &mut step.kind else {
            unreachable!()
        };
        let Lift(read) = &mut result.kind else {
            unreachable!()
        };
        let SeqIndex(_, index) = &mut read.kind else {
            unreachable!()
        };
        **index = s_int(0);
    });
    refuse(|f| {
        f.requires.push(Clause {
            prop: s_bool(true),
            origin: ClauseOrigin::Inline,
            span: Span::DUMMY,
        })
    });
}

#[test]
fn a_different_element_domain_with_the_same_logic_carrier_is_excluded() {
    let mut pb = ProgramBuilder::new("ledger");
    let id = pb.reserve_spec_fn();
    let mut f = SpecFnBuilder::new("ledger", "sum", Ty::MathInt);
    let s = f.param("s", Ty::Seq(Box::new(Ty::Int(IntTy::I64))));
    let len = s_len(f.var(s));
    f.decreases(len.clone());
    let last = s_sub(len.clone(), s_int(1));
    let body = s_if(
        s_eq(len, s_int(0)),
        s_int(0),
        s_add(
            s_call(
                id,
                vec![s_subrange(f.var(s), s_int(0), last.clone())],
                Ty::MathInt,
            ),
            s_lift(s_index(f.var(s), last)),
        ),
    );
    pb.define_spec_fn(id, f.finish(Some(id), body));
    let sums = GuardedSums::from_program(&common::finish(pb)).unwrap();
    assert!(sums.is_empty());
}
