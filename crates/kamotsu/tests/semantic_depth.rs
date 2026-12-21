//! The induction and exact-cost engines share the same nested-loop scheduler.
use makoto_core::{
    equivalence::{self, Mode::FullState},
    refinement::{self, Mode::Timed},
    FnId, Program, StmtKind,
};
use makoto_front::{check_linked_package_as, LanguageProfile, Options};

const DEPTH: usize = 32;

fn nested(extra: &str, increment: &str) -> (Program, FnId, FnId) {
    let mut src = String::from("fn visit(state:&mut u8) { state = 0; }\n");
    for (name, more) in [("original", ""), ("candidate", extra)] {
        let mut body = String::new();
        let call = format!("visit(&mut state); {more}");
        for level in 0..DEPTH {
            let i = format!("level{level}");
            let step = if level + 1 == DEPTH { increment } else { "1" };
            let inner = if level + 1 == DEPTH {
                call.as_str()
            } else {
                ""
            };
            body.push_str(&format!(
                "let mut {i} = 0u8;
                 while {i} < 1 invariant {i} <= 1 decreases 1 - {i} {{
                     {inner}
                     {i} += {step};
                 }}"
            ));
        }
        src.push_str(&format!("fn {name}(state:&mut u8) -> u8 {{ {body} 0 }}\n"));
    }
    src.push_str("fn main() {}");
    let mut p = check_linked_package_as(
        LanguageProfile::V0_2,
        &[("src/main.mkt", src.as_bytes())],
        &Options::default(),
        &[],
    )
    .unwrap()
    .program;
    let id = |name: &str| FnId(p.fns.iter().position(|f| f.name.name == name).unwrap() as u32);
    let (a, b) = (id("original"), id("candidate"));
    // Nest the independently lowered one-trip loops. Each owns its counter
    // and complete increment, and the innermost is the only one with a
    // helper call. This stresses the Core scheduler independently of the
    // front end’s own recursion and source checking budgets.
    for id in [a, b] {
        let block = p.fns[id.index()].body.as_mut().unwrap();
        let ret = block.pop().unwrap();
        assert!(matches!(ret.kind, StmtKind::Return { .. }));
        assert_eq!(block.len(), 2 * DEPTH);
        for _ in 1..DEPTH {
            let child = block.split_off(block.len() - 2);
            let StmtKind::While { body, .. } = &mut block.last_mut().unwrap().kind else {
                panic!("expected loop")
            };
            body.splice(0..0, child);
        }
        block.push(ret);
    }
    (p, a, b)
}

#[test]
fn deep_induction_keeps_helper_writes_and_checks_progress_at_each_cut() {
    let (p, a, b) = nested("state = state +% 0;", "1");
    let proof = equivalence::prove(&p, a, b, FullState).unwrap();
    assert_eq!(proof["max_loop_depth"], DEPTH);
    assert_eq!(proof["inductive_loops"], DEPTH);
    assert_eq!(proof["matched_calls"], 1);
    let (_, pending) = equivalence::lean::generate(&p, a, b).unwrap();
    assert_eq!(pending["lean_loops"], DEPTH);
    assert_eq!(pending["status"], "pending");
    // The concrete helper always writes zero. Its opaque reply need not.
    let (p, a, b) = nested("state = 0;", "1");
    assert!(equivalence::prove(&p, a, b, FullState).is_err());
    let (p, a, b) = nested("", "0");
    assert!(equivalence::prove(&p, a, b, FullState).is_err());
}

#[test]
fn deep_exact_execution_charges_all_enclosing_guards() {
    let (p, a, b) = nested("", "1");
    let timed = |deadline| {
        refinement::prove(
            &p,
            a,
            b,
            Timed {
                deadline,
                predicate: None,
            },
        )
    };
    let proof = timed(1000).unwrap();
    assert_eq!(proof["max_loop_depth"], DEPTH);
    assert_eq!(proof["fully_executed_loops"], DEPTH);
    assert_eq!(proof["matched_calls"], 1);
    let steps = proof["candidate_maximum"]["steps"].as_u64().unwrap();
    assert!(steps >= 2 * DEPTH as u64);
    assert!(timed(steps).is_ok());
    assert!(timed(steps - 1).is_err());
}
