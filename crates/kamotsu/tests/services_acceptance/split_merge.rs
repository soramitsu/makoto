//! Exercise the split package independently of the full release gate.

use super::{acceptance, acceptance_copy, goals, k, SPLIT_OVERLAP};
use makoto_core::{FnId, IntTy, QName};
use makoto_interp::{CheckClass, Interpreter, Outcome, Value};

fn array(xs: &[u32]) -> Value {
    Value::Array(xs.iter().map(|&x| Value::int(x.into(), IntTy::U32)).collect())
}

#[test]
fn merge_preserves_order_and_multiplicity_on_short_inputs() {
    let pkg = kamotsu::load(&acceptance("split")).unwrap();
    let program = pkg.program();
    let name = QName::new("split", "merge");
    let id = program.fns.iter().position(|f| f.name == name).unwrap();
    let interp = Interpreter::new(program).unwrap();
    // Enumerate every valid cut of every short array over three values.
    // This includes duplicates, empty left halves and both u32 endpoints.
    let mut inputs = Vec::new();
    let mut expected = Vec::new();
    for n in 1..=4 {
        for mut code in 0..3_usize.pow(n) {
            let xs: Vec<_> = (0..n)
                .map(|_| {
                    let x = [0, 1, u32::MAX][code % 3];
                    code /= 3;
                    x
                })
                .collect();
            let mut sorted = xs.clone();
            sorted.sort_unstable();
            for m in 0..xs.len() {
                if xs[..m].is_sorted() && xs[m..].is_sorted() {
                    inputs.push((vec![array(&xs), Value::int(m as i128, IntTy::Usize)], vec![]));
                    expected.push(array(&sorted));
                }
            }
        }
    }
    assert_eq!(inputs.len(), 175);
    let runs = interp.run_function_batch(FnId(id as u32), &inputs).unwrap();
    assert_eq!(runs.len(), inputs.len());
    for ((run, want), (args, _)) in runs.iter().zip(expected).zip(inputs) {
        assert_eq!(run.outcome, Outcome::Returned(Value::Unit), "{args:?}");
        assert!(run.contracts_ok() && run.conformance.is_empty(), "{args:?}: {run:?}");
        // Some private lemmas quantify over all u32. Both public postconditions are bounded.
        assert!(!run.unknown.iter().any(|c| c.id.item == name && c.id.class == CheckClass::Postcondition), "{args:?}: {run:?}");
        assert_eq!(run.referents[0], Some(want), "{args:?}");
    }
}

#[test]
fn only_the_overlapping_call_leaves_disjoint_open() {
    // Give both calls enough sorted input for even the longer left loan.
    // Isolating the call keeps the proof independent of merge's later assertions.
    for (call, overlap) in [(SPLIT_OVERLAP.from, false), (SPLIT_OVERLAP.to, true)] {
        let (_d, pkg) = acceptance_copy("split", &[]);
        let file = pkg.join(SPLIT_OVERLAP.file);
        let mut source = std::fs::read_to_string(&file).unwrap();
        source.push_str(&format!(
            "
fn probe(a: &mut [u32], m: usize)
    requires m < a.len()
    requires forall |i in 0..m| a[i] <= a[i + 1]
    requires forall |i in 0..a.len() - m - 1| a[m + i] <= a[m + i + 1]
{{
{call}}}
"
        ));
        std::fs::write(&file, source).unwrap();
        let r = k(&pkg, &["prove", "--item", "split::probe"]);
        assert_eq!(r.code, i32::from(overlap), "{}", r.summary());
        let all = goals(&r);
        assert_eq!(all.iter().filter(|g| g.class == "disjoint").count(), 1, "{all:?}");
        for g in all {
            let expected = if overlap && g.class == "disjoint" { "open" } else { "proved" };
            assert_eq!(g.status, expected, "{g:?}");
        }
    }
}
