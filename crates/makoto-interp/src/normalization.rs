//! Deterministic reduction of closed tests. Only direct test assertions
//! participate. Callee contracts, loop invariants, and other obligations
//! retain their separate modular proofs.

use crate::{exec::Machine, on_big_stack, Limits};
use makoto_core::{closed_test_assertions, FnId, Program};
use std::collections::BTreeMap;

/// Replay data for one complete, normally returning closed test.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TestReduction {
    /// Core statement steps, including calls and loop iterations.
    pub steps: u64,
    /// Number of true evaluations of each direct assertion by Core site.
    /// An absent site was never reached during this complete reduction.
    pub visits: BTreeMap<u32, u64>,
}

// Proof bounds are independent of command-line options and interpreter defaults.
pub(crate) const LIMITS: Limits = Limits {
    max_steps: 100_000_000,
    max_call_depth: 2_000,
    max_output_bytes: 0,
    max_workspace_bytes: 0,
    max_spec_steps: 2_000_000,
    max_spec_depth: 1_000,
    max_records: 1,
};

/// Normalize a nullary, deterministic Core test from its unique entry state.
/// Returns `None` on unsupported Core, a fault, an exhausted limit, or any
/// reached direct assertion that fails to reduce to true. A successful result
/// says nothing about calls with inputs other than those made by this test.
pub fn normalize_test(program: &Program, test: FnId) -> Option<TestReduction> {
    on_big_stack(|| {
        makoto_validate::validate_partial(program).ok()?;
        closed_test_assertions(program, test)?;
        Machine::reduce_test(program, test, LIMITS)
    })
    .ok()?
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Interpreter;
    use makoto_core::*;
    use makoto_validate::{build::*, samples, validate_partial};

    fn fixture(f: FnBuilder, body: Block) -> (Program, FnId) {
        let mut pb = ProgramBuilder::new("closed");
        let test = pb.add_fn(f.finish(body));
        let program = pb.finish();
        validate_partial(&program).unwrap();
        (program, test)
    }

    fn loop_case(bound: i128, take_branch: bool) -> (Program, FnId) {
        let mut f = FnBuilder::new("main", "count", Ty::Unit);
        f.test();
        let i = f.local_mut("i", Ty::Int(IntTy::U8));
        let lt = f.temp(Ty::Bool);
        let next = f.temp(Ty::Int(IntTy::U8));
        let n = s_lift(f.var(i));
        let byte = |v| cint(v, IntTy::U8);
        let body = vec![
            let_(i, use_(byte(0))),
            while_(
                vec![let_(lt, bin(BinOp::Lt, copy(i), byte(3)))],
                copy(lt),
                vec![],
                vec![s_sub(s_int(3), n.clone())],
                vec![
                    assert_(s_lt(n.clone(), s_int(bound))),
                    let_(next, bin(BinOp::Add, copy(i), byte(1))),
                    assign(pl(i), copy(next)),
                ],
            ),
            if_(cbool(take_branch), vec![assert_(s_bool(false))], vec![]),
            assert_(s_eq(n, s_int(3))),
            ret_unit(),
        ];
        fixture(f, body)
    }

    #[test]
    fn every_iteration_and_the_complete_return_are_required() {
        let (p, id) = loop_case(3, false);
        assert_eq!(closed_test_assertions(&p, id), Some(vec![3, 7, 8]));
        let reduction = normalize_test(&p, id).unwrap();
        assert_eq!(reduction.visits, BTreeMap::from([(3, 3), (8, 1)]));
        let run = Interpreter::new(&p).unwrap().run_function(id, &[], &[], &mut vec![]).unwrap();
        assert_eq!(reduction.steps, run.steps);
        assert_eq!(run.stats.held, 7); // Four assertions and three decreases.
        let short = Limits { max_steps: reduction.steps - 1, ..LIMITS };
        assert_eq!(Machine::reduce_test(&p, id, short), None);
        let short = Limits { max_spec_steps: 1, ..LIMITS };
        assert_eq!(Machine::reduce_test(&p, id, short), None);
        for (bound, take_branch) in [(2, false), (3, true)] {
            let (changed, root) = loop_case(bound, take_branch);
            assert_eq!(normalize_test(&changed, root), None);
        }
    }

    #[test]
    fn ordinary_checks_can_mask_unknown_operands_but_proofs_cannot() {
        let mut f = FnBuilder::new("main", "undecided", Ty::Unit);
        f.test();
        let x = f.binder("x", Ty::MathInt);
        let unknown = s_forall(vec![x], s_bool(true));
        let (p, id) = fixture(f, vec![assert_(s_or(unknown, s_bool(true))), ret_unit()]);
        let run = Interpreter::new(&p).unwrap().run_function(id, &[], &[], &mut vec![]).unwrap();
        assert_eq!(run.stats.held, 1);
        assert_eq!(normalize_test(&p, id), None);
    }

    #[test]
    fn ill_defined_claims_late_faults_and_unsupported_ghosts_stay_open() {
        for body in [
            vec![assert_(s_eq(s_div(s_int(1), s_int(0)), s_int(0))), ret_unit()],
            vec![assert_(s_bool(true)), unreachable()],
            vec![assert_(s_bool(true)), ghost(GhostKind::Assume { prop: s_bool(true) }), ret_unit()],
        ] {
            let mut f = FnBuilder::new("main", "refused", Ty::Unit);
            f.test();
            let (p, id) = fixture(f, body);
            assert_eq!(normalize_test(&p, id), None);
        }
    }

    #[test]
    fn mutable_calls_reduce_their_implementation_and_only_count_test_sites() {
        let mut p = samples::transfer();
        let id = find_fn(&p, "main", "test_conserves").unwrap();
        let transfer = find_fn(&p, "main", "transfer").unwrap();
        assert_eq!(normalize_test(&p, transfer), None);
        let reduction = normalize_test(&p, id).unwrap();
        assert_eq!(reduction.visits, BTreeMap::from([(4, 1), (5, 1)]));
        // Leave the callee's contract and boolean result intact. Debit both
        // balances, so only the post-call sum can reveal the changed body.
        let body = p.fns[transfer.index()].body.as_mut().unwrap();
        let StmtKind::Let { rv: Rvalue::Binary { op, .. }, .. } = &mut body[7].kind else { panic!() };
        assert_eq!(*op, BinOp::Add);
        *op = BinOp::Sub;
        validate_partial(&p).unwrap();
        assert_eq!(normalize_test(&p, id), None);
    }

    #[test]
    fn effects_are_rejected_even_in_untaken_branches() {
        let mut f = FnBuilder::new("main", "no_output", Ty::Unit);
        f.test().uses(Effect::Io);
        let emit = call(None, intrinsic_id(Intrinsic::Println), vec![]);
        let (p, id) = fixture(f, vec![if_(cbool(false), vec![emit], vec![]), assert_(s_bool(true)), ret_unit()]);
        assert_eq!(normalize_test(&p, id), None);
    }
}
