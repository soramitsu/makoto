//! Golden tests: for each sample program the exact `Defs`/`Goals` text and the goal list
//! (ids, classes, digests, ledger dependence) are checked in under `tests/golden/<name>/`
//! and compared byte for byte. Run with `UKEHI_BLESS=1` to regenerate after an intended
//! change (and review the diff: these bytes are what verifiers hash).

mod common;

use makoto_core::Program;
use std::path::PathBuf;
use ukehi::*;

fn golden_dir(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests").join("golden").join(name)
}

pub fn goal_list(obs: &Obligations, b: &LeanBundle) -> String {
    let mut out = String::new();
    for (o, g) in obs.list.iter().zip(&b.goal_names) {
        out.push_str(&format!("G{} {} {} {}", g.number, o.id, o.class.as_str(), g.digest));
        if !o.depends_on.is_empty() {
            out.push_str(&format!(" depends_on={}", o.depends_on.join(",")));
        }
        out.push('\n');
    }
    for e in &obs.ledger {
        out.push_str(&format!("ledger {} {}\n", e.kind.as_str(), e.id));
    }
    out
}

fn check(name: &str, p: &Program) {
    makoto_validate::validate(p).unwrap_or_else(|d| panic!("{name}: {d:#?}"));
    let obs = enumerate(p).unwrap_or_else(|d| panic!("{name}: {d:#?}"));
    let b = emit(p, &obs).unwrap_or_else(|d| panic!("{name}: {d:#?}"));
    // Determinism: a second run yields the same bytes.
    let obs2 = enumerate(p).unwrap();
    let b2 = emit(p, &obs2).unwrap();
    assert_eq!(b.defs, b2.defs);
    assert_eq!(b.goals, b2.goals);
    let files = [("Defs.lean", b.defs.clone()), ("Goals.lean", b.goals.clone()), ("goals.txt", goal_list(&obs, &b))];
    let dir = golden_dir(name);
    if std::env::var_os("UKEHI_BLESS").is_some() {
        std::fs::create_dir_all(&dir).unwrap();
        for (f, text) in &files {
            std::fs::write(dir.join(f), text).unwrap();
        }
        return;
    }
    for (f, text) in &files {
        let path = dir.join(f);
        let want = std::fs::read_to_string(&path).unwrap_or_else(|_| panic!("missing golden file {}; run with UKEHI_BLESS=1", path.display()));
        if want != *text {
            let (wl, gl): (Vec<_>, Vec<_>) = (want.lines().collect(), text.lines().collect());
            let k = wl.iter().zip(&gl).position(|(a, b)| a != b).unwrap_or(wl.len().min(gl.len()));
            panic!(
                "{name}/{f} differs from the golden bytes at line {}:\n  golden:    {:?}\n  generated: {:?}\n(run with UKEHI_BLESS=1 after an intended change)",
                k + 1,
                wl.get(k),
                gl.get(k)
            );
        }
    }
}

#[test]
fn large_bundle_retains_goal_order_and_first_print_error() {
    let program = makoto_validate::samples::binary_search();
    let mut obs = enumerate(&program).unwrap();
    obs.list = obs.list.iter().cycle().take(513).cloned().collect();
    for (i, obligation) in obs.list.iter_mut().enumerate() {
        obligation.id = format!("goal-{i}");
    }
    assert_eq!(emit_with_jobs(&program, &obs, 4), emit(&program, &obs));

    // Invalid binders in two different worker chunks must report the earlier goal.
    for i in [158, 401] {
        obs.list[i].goal.claim = term::Term::Var(u64::MAX);
    }
    let error = emit_with_jobs(&program, &obs, 4).unwrap_err();
    assert_eq!(error, emit(&program, &obs).unwrap_err());
    assert!(error[0].message.contains("goal-158"));
}

#[test]
fn binary_search() {
    check("binary_search", &makoto_validate::samples::binary_search());
}

#[test]
fn transfer() {
    check("transfer", &makoto_validate::samples::transfer());
}

#[test]
fn faults() {
    check("faults", &makoto_validate::samples::faults());
}

#[test]
fn factorial() {
    check("factorial", &makoto_validate::samples::factorial());
}

#[test]
fn aggregates() {
    check("aggregates", &makoto_validate::samples::aggregates());
}

#[test]
fn worked_example() {
    check("get_or_zero", &common::get_or_zero());
}

#[test]
fn equal_statement_pair() {
    check("assert_pair", &common::assert_pair());
}

#[test]
fn recursive_spec_functions() {
    check("ledger_sum", &common::ledger_sum());
    check("used_recursive_let", &common::used_recursive_let());
}

#[test]
fn round_five_fixtures() {
    check("wildcard_match_self_call", &common::wildcard_match_self_call());
    check("unused_recursive_let", &common::unused_recursive_let());
    check("guarded_recursion", &common::guarded_recursion());
    check("cross_item_capture", &common::cross_item_capture());
    check("search_sorted", &common::search_sorted());
    check("keep_slice", &common::keep_slice());
    check("touch_slice", &common::touch_slice());
}

#[test]
fn every_sample_is_covered() {
    let names: Vec<&str> = makoto_validate::samples::all().iter().map(|(n, _)| *n).collect();
    for n in names {
        assert!(
            ["binary_search", "transfer", "faults", "factorial", "aggregates"].contains(&n),
            "sample `{n}` has no golden test"
        );
    }
}
