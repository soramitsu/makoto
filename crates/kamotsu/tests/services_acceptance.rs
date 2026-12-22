//! The acceptance suite of the services profile (`kotowari/09-services.md` §4): the seven
//! packages under `examples/0.2/`, each checked, tested, proved with no open obligation,
//! released and verified under its own verifier policy (`Kotowari.toml`: the strict
//! built-in policy with `[capabilities] allow` set to the package's grant, and
//! `allow_partial = true` for `echo` only), with the Lean installation hidden; then each
//! rejection fixture of the table, applied as a mutant to a scratch copy and refused at the
//! stated point with obligations regenerated.
//!
//! The packages follow ch. 06 §4: a harness `main`, contracts against `spec fn` models in
//! `.spec.mkt`, a proved positive and a proved negative example for every public exec
//! function, and `#[test]`s. The inventory tests at the end check those conventions and the
//! mutant anchors. Host qualifications name the required tools. Pending end-to-end tests
//! name the lanes that implement the features each package uses.

mod common;
#[path = "services_acceptance/echo_trace.rs"]
mod echo_trace;
mod services_common;
#[path = "services_acceptance/split_merge.rs"]
mod split_merge;

use common::*;
use services_common::*;

/// One rejection fixture of 09 §4: a replacement of exactly one occurrence of `from` by
/// `to` in `file` of package `package`.
struct Mutant {
    package: &'static str,
    file: &'static str,
    from: &'static str,
    to: &'static str,
}

/// amount: accept a leading `+` → `postcondition` open (the accept-set clause of `parse`,
/// which the table calls the canonical-string clause).
const AMOUNT_PLUS: Mutant = Mutant {
    package: "amount",
    file: "src/amount.mkt",
    from: "    let start: usize = 0;\n",
    to: "    let start: usize = if s[0] == 43 { 1 } else { 0 };\n",
};

/// split: lend `&mut a[0..m + 1]` with `&mut a[m..n]` → `disjoint` open.
const SPLIT_OVERLAP: Mutant = Mutant {
    package: "split",
    file: "src/split.mkt",
    from: "    merge_halves(&mut a[0..m], &mut a[m..a.len()]);\n",
    to: "    merge_halves(&mut a[0..m + 1], &mut a[m..a.len()]);\n",
};

/// sorted: weaken `Key::cmp`'s `ensures` → `impl_contract` open.
const SORTED_WEAK_CMP: Mutant = Mutant {
    package: "sorted",
    file: "src/key.mkt",
    from: "        ensures (result == Ordering::Equal) == (self == other)\n",
    to: "        ensures (result == Ordering::Equal) ==> (self == other)\n",
};

/// sorted: delete the `le_trans` proof → `E0431`.
const SORTED_NO_TRANS: Mutant = Mutant {
    package: "sorted",
    file: "src/key.mkt",
    from: "    lemma le_trans(a: Key, b: Key, c: Key)\n        requires Key::le(a, b) && Key::le(b, c)\n        ensures Key::le(a, c)\n    {}\n\n",
    to: "",
};

/// router: coerce a handler that may return status 0 → `postcondition` open at the
/// coercion span.
const ROUTER_STATUS_ZERO: Mutant = Mutant {
    package: "router",
    file: "src/router.mkt",
    from: "        ensures 100 <= result.status && result.status < 600 && result.body.len() <= 64\n",
    to: "        ensures (100 <= result.status && result.status < 600 && result.body.len() <= 64) || result.status == 0\n",
};

/// kvstore: `vec_push` without `vec_try_reserve` → `precondition` open (`len < cap`).
const KVSTORE_NO_RESERVE: Mutant = Mutant {
    package: "kvstore",
    file: "src/kvstore.mkt",
    from: "    let reserved = vec_try_reserve(&mut v, 1);\n    if !reserved {\n        return Err(AllocError);\n    }\n",
    to: "",
};

const KVSTORE_WRONG_BYTE: Mutant = Mutant {
    package: "kvstore",
    file: "src/kvstore.mkt",
    from: "push_byte(&mut v, b[i])?",
    to: "push_byte(&mut v, 0u8)?",
};

/// fees: compute the overage product in `u64` → `overflow` open.
const FEES_U64_PRODUCT: Mutant = Mutant {
    package: "fees",
    file: "src/fees.mkt",
    from: "    (s.overage as u128) * (diff as u128)\n",
    to: "    (s.overage * diff) as u128\n",
};

/// Per-charge waivers do not preserve the total collected across a split.
const FEES_COLLECTED_ADDITIVE: Mutant = Mutant {
    package: "fees",
    file: "src/main.mkt",
    from: "collected1 + collected2 == 3",
    to: "collected1 + collected2 == collected",
};

/// echo: a lock body calling `os_send` → `E0702`.
const ECHO_SEND_UNDER_LOCK: Mutant = Mutant {
    package: "echo",
    file: "src/main.mkt",
    from: "        stats.with_lock(|st: &mut Stats| record(&mut st, got, put));\n",
    to: "        stats.with_lock(|st: &mut Stats| { let echoed: i64 = os_send(conn, &buf, 0, 1, 0); record(&mut st, got, put) });\n",
};

/// echo: a separate verifier policy with `allow_partial = false` must refuse the release.
const ECHO_STRICT_PARTIAL: Mutant = Mutant {
    package: "echo",
    file: "Kotowari.toml",
    from: "allow_partial = true\n",
    to: "allow_partial = false\n",
};

const MUTANTS: [&Mutant; 11] = [
    &AMOUNT_PLUS,
    &SPLIT_OVERLAP,
    &SORTED_WEAK_CMP,
    &SORTED_NO_TRANS,
    &ROUTER_STATUS_ZERO,
    &KVSTORE_NO_RESERVE,
    &KVSTORE_WRONG_BYTE,
    &FEES_U64_PRODUCT,
    &FEES_COLLECTED_ADDITIVE,
    &ECHO_SEND_UNDER_LOCK,
    &ECHO_STRICT_PARTIAL,
];

/// The seven packages with their path dependencies.
const PACKAGES: [(&str, &[&str]); 7] = [
    ("amount", &[]),
    ("split", &[]),
    ("sorted", &[]),
    ("router", &[]),
    ("kvstore", &[]),
    ("fees", &[]),
    ("echo", &["net"]),
];

fn deps(name: &str) -> &'static [&'static str] {
    PACKAGES.iter().find(|(n, _)| *n == name).map(|(_, d)| *d).unwrap()
}

/// A scratch copy of the package with the mutant applied.
fn mutated(m: &Mutant) -> (Dir, std::path::PathBuf) {
    let (d, pkg) = acceptance_copy(m.package, deps(m.package));
    edit(&pkg.join(m.file), m.from, m.to);
    (d, pkg)
}

/// `check` (no diagnostic error), `test` (every `#[test]` and example passes in the
/// interpreter), `prove` (every obligation proved, Lean hidden), `build --release` and
/// `verify --policy Kotowari.toml` (accepted).
fn passes_end_to_end(name: &str) {
    let (_d, pkg) = acceptance_copy(name, deps(name));
    let goals = accepted(&pkg);
    assert!(!goals.is_empty(), "{name}: no obligation at all");
    let t = k(&pkg, &["test"]);
    assert_eq!(t.code, 0, "{name}: test: {}", t.summary());
    released_and_verified(&pkg, name, "Kotowari.toml");
}

/// Ordinary compilation replays all source obligations before any test runs.
fn proves_and_runs_without_lean(name: &str, tests: usize, examples: usize) {
    let (_d, pkg) = acceptance_copy(name, deps(name));
    let r = k(&pkg, &["test"]);
    assert_eq!(r.code, 0, "{}", r.summary());
    for (kind, minimum) in [("test", tests), ("example", examples)] {
        let rows: Vec<_> = r.messages.iter().filter(|m| m["kind"] == kind).collect();
        assert!(rows.len() >= minimum && rows.iter().all(|m| m["passed"] == true), "{kind}: {rows:?}");
    }
}

/// A native skip emits a warning and can still give the command a zero exit
/// status. Check the entire set of executed cases for each requested mode.
fn passed_cases(run: &Run, mode: &str) -> Vec<(String, String)> {
    let mut cases = Vec::new();
    for m in &run.messages {
        if m["mode"] != mode || !matches!(m["kind"].as_str(), Some("test" | "example")) {
            continue;
        }
        assert!(m["passed"] == true && m["skipped"] != true, "{mode}: {m}");
        cases.push((m["kind"].as_str().unwrap().to_owned(), m["name"].as_str().unwrap().to_owned()));
    }
    assert!(!cases.is_empty(), "no {mode} cases: {}", run.summary());
    cases.sort();
    assert!(cases.windows(2).all(|pair| pair[0] != pair[1]), "duplicate {mode} case: {cases:?}");
    cases
}

/// `kamotsu test --native` agrees with the interpreter for scheduler seeds 0 to 15.
fn native_agrees(name: &str, pkg: &std::path::Path) {
    for seed in 0..16 {
        let seed = seed.to_string();
        let reference = k(pkg, &["test", "--sched-seed", &seed]);
        assert_eq!(reference.code, 0, "{name} seed {seed}: {}", reference.summary());
        let expected = passed_cases(&reference, "interpreter");
        let native = k(pkg, &["test", "--native", "--sched-seed", &seed]);
        assert_eq!(native.code, 0, "{name} seed {seed}: {}", native.summary());
        assert_eq!(passed_cases(&native, "interpreter"), expected, "{name} seed {seed}");
        assert_eq!(passed_cases(&native, "native"), expected, "{name} seed {seed}");
    }
}

/// Linux's static musl recipe supports the seed sweep. Sanitizer builds of
/// generated packages require the separate Xcode qualification.
#[cfg(target_os = "linux")]
#[test]
#[ignore = "enabled by lane L10a: requires the host native release tools"]
fn linux_native_seed_sweep() {
    require(&[&NATIVE_RELEASE_TOOLS]);
    for (name, dependencies) in PACKAGES {
        let (_d, pkg) = acceptance_copy(name, dependencies);
        native_agrees(name, &pkg);
    }
}

fn native_agrees_and_sanitizers_clean(name: &str) {
    require(&[&NATIVE_TOOLS]);
    let (_d, pkg) = acceptance_copy(name, deps(name));
    native_agrees(name, &pkg);
    let r = k(&pkg, &["test", "--native", "--sanitize"]);
    assert_eq!(r.code, 0, "{name}: test --native --sanitize: {}", r.summary());
    let expected = passed_cases(&r, "interpreter");
    for mode in ["native", "asan", "tsan"] {
        assert_eq!(passed_cases(&r, mode), expected, "{name} {mode}");
    }
    let all = format!("{}{}", String::from_utf8_lossy(&r.stdout), r.stderr);
    for report in ["AddressSanitizer", "LeakSanitizer", "ThreadSanitizer"] {
        assert!(!all.contains(report), "{name}: {report} reported:\n{all}");
    }
}

/// Exercise the checked programs even while open source obligations block
/// `kamotsu test`. Keep the end-to-end release checks separate.
#[test]
fn amount_router_and_echo_run_their_tests_and_examples() {
    for (name, min_tests, min_examples) in [("amount", 2, 16), ("router", 2, 4), ("echo", 4, 14)] {
        let pkg = kamotsu::load(&acceptance(name)).unwrap();
        let interp = makoto_interp::Interpreter::new(pkg.program()).unwrap();
        let tests = interp.run_tests(&mut std::io::sink()).unwrap();
        assert!(tests.constants.ok() && tests.constants.undecided.is_empty(), "{name}: {:?}", tests.constants);
        assert!(tests.tests.len() >= min_tests, "{name}: missing source tests");
        for t in tests.tests {
            assert!(t.passed() && t.run.unknown.is_empty(), "{name}: {t:?}");
        }
        let examples = interp.run_examples(&mut std::io::sink()).unwrap();
        assert!(examples.examples.len() >= min_examples, "{name}: missing specification examples");
        for e in examples.examples {
            assert!(e.passed() && e.run.as_ref().is_some_and(|r| r.unknown.is_empty()), "{name}: {e:?}");
        }
    }
}

// ---- 1. amount -------------------------------------------------------------------------------

#[test]
#[ignore = "enabled by lane L11: requires the host native release tools for amount"]
fn amount_passes() {
    require(&[&NATIVE_RELEASE_TOOLS]);
    passes_end_to_end("amount");
}

#[test]
fn amount_proves_and_runs_without_lean() {
    proves_and_runs_without_lean("amount", 2, 16);
}

#[test]
fn amount_checks_the_parse_result_tag_and_payload() {
    const ITEM: &str = "main::parses_and_formats_canonically";
    const EXPECTED: &str = "Ok(m) => m == 1250, Err(_) => false";
    for wrong in ["Ok(m) => m == 1251, Err(_) => false", "Ok(_) => false, Err(_) => true"] {
        let (_d, pkg) = acceptance_copy("amount", &[]);
        let main = pkg.join("src/main.mkt");
        edit(&main, EXPECTED, wrong);
        let line = line_of(&main, wrong);
        let r = k(&pkg, &["prove", "--native-proofs", "--item", ITEM]);
        assert_eq!(r.code, 1, "{}", r.summary());
        let all = goals(&r);
        assert_eq!(all.len(), 6, "{all:?}");
        let open: Vec<_> = all.iter().filter(|g| g.status != "proved").collect();
        assert_eq!(open.len(), 1, "{all:?}");
        let g = open[0];
        assert_eq!(g.status, "open", "{g:?}");
        assert_eq!(g.class, "assert", "{g:?}");
        assert_eq!(g.item, item_of(ITEM), "{g:?}");
        assert_eq!(g.line, line, "{g:?}");
    }
}

#[test]
fn amount_rejects_a_leading_plus() {
    let (_d, pkg) = mutated(&AMOUNT_PLUS);
    // A sign moves the digit run away from byte zero. The new run assertion
    // and three return-site checks reopen, including the accept-set clause.
    let run = line_of(&pkg.join("src/amount.mkt"), "assert run(s@, n as int) == k;");
    let spec = pkg.join("src/amount.spec.mkt");
    let value = line_of(&spec, "ensures accepted(s@) ==> is_ok(result)");
    let accept = line_of(&spec, "ensures is_ok(result) ==> accepted(s@);");
    let post = |line| open(Item::Is("parse"), "postcondition", "src/amount.spec.mkt", line);
    open_exactly(&pkg, &[
        open(Item::Is("parse"), "assert", "src/amount.mkt", run),
        post(accept), post(accept), post(value),
    ]);
}

// ---- 2. split --------------------------------------------------------------------------------

#[test]
#[ignore = "enabled by lane L11: requires the host native release tools for split"]
fn split_passes() {
    require(&[&NATIVE_RELEASE_TOOLS]);
    passes_end_to_end("split");
}

#[test]
fn split_proves_and_runs_without_lean() {
    proves_and_runs_without_lean("split", 3, 4);
}

#[test]
fn split_rejects_overlapping_halves() {
    let (_d, pkg) = mutated(&SPLIT_OVERLAP);
    let line = line_of(&pkg.join("src/split.mkt"), "merge_halves(&mut a[0..m + 1]");
    // The overlap also falsifies goals of `merge` that rely on the halves (the left one is
    // no longer sorted); none of another item may change.
    open_including(&pkg, &[open(Item::Is("merge"), "disjoint", "src/split.mkt", line)], &[Item::Is("merge")]);
}

// ---- 3. sorted -------------------------------------------------------------------------------

#[test]
#[ignore = "enabled by lane L11: requires the host native release tools for sorted"]
fn sorted_passes() {
    require(&[&NATIVE_RELEASE_TOOLS]);
    passes_end_to_end("sorted");
}

#[test]
fn sorted_proves_and_runs_without_lean() {
    proves_and_runs_without_lean("sorted", 3, 16);
}

#[test]
fn sorted_rejects_a_weak_cmp() {
    let (_d, pkg) = mutated(&SORTED_WEAK_CMP);
    // The weakened clause leaves the trait's `ensures` unrefined. Goals of the generic
    // functions' `u64` instances must not change; any other collateral is in Key's items.
    let key = Item::Has(&["Key"]);
    open_including(&pkg, &[open_anywhere(Item::Has(&["Key as ", "Ord>::cmp"]), "impl_contract")], &[key]);
}

#[test]
fn sorted_rejects_a_missing_law() {
    let (_d, pkg) = mutated(&SORTED_NO_TRANS);
    refused_with(&pkg, "E0431", "le_trans");
}

/// Compare raw Ukehi statements before proof search. The trait has two result
/// clauses, both of which must be established from the actual impl contract.
#[test]
fn sorted_weakening_a_key_contract_preserves_the_integer_instances() {
    let statements = |path: &std::path::Path| {
        let pkg = kamotsu::load(path).unwrap();
        let program = pkg.program();
        let ob = ukehi::enumerate_with(program, ukehi::Rules::V2).unwrap();
        ukehi::emit_with_jobs(program, &ob, 1).unwrap().goal_names
            .into_iter().map(|g| (g.id.to_string(), g.digest))
            .collect::<std::collections::BTreeMap<_, _>>()
    };
    let before = statements(&acceptance("sorted"));
    let (_d, pkg) = mutated(&SORTED_WEAK_CMP);
    let after = statements(&pkg);
    assert!(before.keys().eq(after.keys()));
    for method in ["insertion_sort", "binary_search", "count", "sorted_le"] {
        for ty in ["u64", "key::Key"] {
            let prefix = format!("sorted::{method}<{ty}>#");
            assert!(before.keys().any(|id| id.starts_with(&prefix)), "{prefix}");
        }
    }
    let mut refinements = 0;
    for (id, digest) in &before {
        if id.contains("<u64>") {
            assert_eq!(digest, &after[id], "{id}");
        }
        if id.starts_with("key::<key::Key as cmp::Ord>::cmp#d.impl_contract.") {
            assert_ne!(digest, &after[id], "{id}");
            refinements += 1;
        }
    }
    assert_eq!(refinements, 2);
}

#[test]
fn sorted_weakening_a_key_contract_reopens_the_equality_guarantee() {
    const CMP: &str = "key::<key::Key as cmp::Ord>::cmp";
    for weak in [false, true] {
        let (_d, pkg) = if weak { mutated(&SORTED_WEAK_CMP) } else { acceptance_copy("sorted", &[]) };
        let r = k(&pkg, &["prove", "--native-proofs", "--item", CMP]);
        assert_eq!(r.code, i32::from(weak), "{}", r.summary());
        let all = goals(&r);
        assert_eq!(all.len(), 4, "{all:?}");
        let equality = format!("{CMP}#d.impl_contract.2");
        assert!(all.iter().any(|g| g.id == equality), "{all:?}");
        for g in all {
            let expected = if weak && g.id == equality { "open" } else { "proved" };
            assert_eq!(g.status, expected, "{g:?}");
        }
    }
}

// ---- 4. router -------------------------------------------------------------------------------

#[test]
#[ignore = "enabled by lane L11: requires the host native release tools for router"]
fn router_passes() {
    require(&[&NATIVE_RELEASE_TOOLS]);
    passes_end_to_end("router");
}

#[test]
fn router_proves_and_runs_without_lean() {
    proves_and_runs_without_lean("router", 2, 4);
}

#[test]
fn router_rejects_a_status_zero_handler() {
    let (_d, pkg) = mutated(&ROUTER_STATUS_ZERO);
    let line = line_of(&pkg.join("src/router.mkt"), "    let teapot: Handler = move |q: &Request| -> Response");
    open_exactly(&pkg, &[open(Item::Has(&["{fn#", "}::call"]), "postcondition", "src/router.mkt", line)]);
}

// ---- 5. kvstore ------------------------------------------------------------------------------

#[test]
#[ignore = "enabled by lane L11: requires the host native release tools for kvstore"]
fn kvstore_passes() {
    require(&[&NATIVE_RELEASE_TOOLS]);
    passes_end_to_end("kvstore");
}

#[test]
fn kvstore_proves_and_runs_without_lean() {
    proves_and_runs_without_lean("kvstore", 3, 34);
}

#[test]
fn kvstore_rejects_push_without_reserve() {
    let (_d, pkg) = mutated(&KVSTORE_NO_RESERVE);
    let line = line_of(&pkg.join("src/kvstore.mkt"), "    vec_push(&mut v, b);");
    open_exactly(&pkg, &[open(Item::Is("push_byte"), "precondition", "src/kvstore.mkt", line)]);
}

/// Check the actual linked package, including its recursive declarations.
#[test]
fn kvstore_push_byte_requires_capacity() {
    for omit_reserve in [false, true] {
        let (_d, pkg) = if omit_reserve { mutated(&KVSTORE_NO_RESERVE) } else { acceptance_copy("kvstore", &[]) };
        let code = pkg.join("src/kvstore.mkt");
        let r = k(&pkg, &["prove", "--native-proofs", "--item", "kvstore::push_byte"]);
        assert_eq!(r.code, i32::from(omit_reserve), "{}", r.summary());
        let all = goals(&r);
        let line = line_of(&code, "    vec_push(&mut v, b);");
        assert_eq!(all.len(), if omit_reserve { 3 } else { 5 }, "{all:?}");
        assert_eq!(all.iter().filter(|g| g.class == "precondition").count(), 1, "{all:?}");
        for g in all {
            if g.class == "precondition" {
                assert_eq!(g.line, line, "{g:?}");
            }
            let expected = if omit_reserve && g.class == "precondition" { "open" } else { "proved" };
            assert_eq!(g.status, expected, "{g:?}");
        }
    }
}

#[test]
fn kvstore_copy_bytes_checks_each_prefix() {
    let (_d, pkg) = acceptance_copy("kvstore", &[]);
    for (name, count) in [("kvstore::copy_bytes", 25), ("kvstore::same_bytes", 3)] {
        let run = k(&pkg, &["prove", "--native-proofs", "--item", name]);
        assert_eq!(run.code, 0, "{}", run.summary());
        let all = goals(&run);
        assert_eq!(all.len(), count, "{all:?}");
        assert!(all.iter().all(|g| g.status == "proved"), "{all:?}");
    }

    // The new proof must still relate the actual append to the input.
    let (_d, wrong) = mutated(&KVSTORE_WRONG_BYTE);
    let run = k(&wrong, &["prove", "--native-proofs", "--item", "kvstore::copy_bytes"]);
    assert_eq!(run.code, 1, "{}", run.summary());
    let all = goals(&run);
    let open: Vec<_> = all.iter().filter(|g| g.status != "proved").collect();
    assert_eq!(open.len(), 1, "{all:?}");
    assert_eq!(open[0].status, "open");
    assert_eq!(open[0].id, "kvstore::copy_bytes#s7.invariant_preserved.2");
}

#[test]
fn kvstore_push_node_keeps_the_previous_history() {
    let args = ["prove", "--native-proofs", "--item", "kvstore::push_node"];
    let (_d, pkg) = acceptance_copy("kvstore", &[]);
    let run = k(&pkg, &args);
    assert_eq!(run.code, 0, "{}", run.summary());
    let all = goals(&run);
    assert_eq!(all.len(), 8, "{all:?}");
    assert!(all.iter().all(|g| g.status == "proved"), "{all:?}");

    // Dropping the tail still gives a nonempty stack with decreasing depths.
    // The field postcondition must also tie it to the previous stack.
    edit(&pkg.join("src/kvstore.mkt"), "(*node).rest = rest;", "(*node).rest = None;");
    let cut = k(&pkg, &args);
    assert_eq!(cut.code, 1, "{}", cut.summary());
    let all = goals(&cut);
    let open: Vec<_> = all.iter().filter(|g| g.status != "proved").collect();
    assert_eq!(open.len(), 1, "{all:?}");
    assert_eq!(open[0].status, "open");
    assert_eq!(open[0].id, "kvstore::push_node#s12.postcondition.2");
}

#[test]
fn kvstore_proves_all_four_empty_buckets_before_use() {
    let (_d, pkg) = acceptance_copy("kvstore", &[]);
    for (name, count) in [
        ("collections::valid_zero", 2),
        ("collections::include_zero", 2),
        ("collections::valid_empty_buckets", 14),
        ("collections::collections::HashMap<string::String,Vec<u8>>::new", 5),
    ] {
        let run = k(&pkg, &["prove", "--native-proofs", "--item", name]);
        assert_eq!(run.code, 0, "{}", run.summary());
        let all = goals(&run);
        assert_eq!(all.len(), count, "{all:?}");
        assert!(all.iter().all(|g| g.status == "proved"), "{all:?}");
    }
}

#[test]
fn kvstore_lookup_proves_the_helpers_and_checks_the_returned_byte() {
    let (_d, pkg) = acceptance_copy("kvstore", &[]);
    let item = "main::put_then_get_returns_the_value";
    // Proving the caller alone can leave the lemmas it used unproved.
    for (name, count) in [("main::inserted_lookup", 1), ("main::known_lookup", 3), (item, 9)] {
        let run = k(&pkg, &["prove", "--native-proofs", "--item", name]);
        assert_eq!(run.code, 0, "{}", run.summary());
        let all = goals(&run);
        assert_eq!(all.len(), count, "{all:?}");
        assert!(all.iter().all(|g| g.status == "proved"), "{all:?}");
    }

    edit(&pkg.join("src/main.mkt"), "v@ == [118]", "v@ == [119]");
    let wrong = k(&pkg, &["prove", "--native-proofs", "--item", item]);
    assert_eq!(wrong.code, 1, "{}", wrong.summary());
    let all = goals(&wrong);
    let open: Vec<_> = all.iter().filter(|g| g.status != "proved").collect();
    assert_eq!(open.len(), 1, "{all:?}");
    assert_eq!(open[0].status, "open");
    assert_eq!(open[0].id, "main::put_then_get_returns_the_value#s12.assert.1");
}

#[test]
fn kvstore_proves_the_saved_lookup_at_the_history_head() {
    let (_d, pkg) = acceptance_copy("kvstore", &[]);
    let item = "kvstore::pushed_lookup";
    for (name, count) in [
        ("kvstore::copied_value", 3),
        ("kvstore::copied_lookup", 5),
        (item, 1),
    ] {
        let run = k(&pkg, &["prove", "--native-proofs", "--item", name]);
        assert_eq!(run.code, 0, "{}", run.summary());
        let all = goals(&run);
        assert_eq!(all.len(), count, "{name}: {all:?}");
        assert!(all.iter().all(|g| g.status == "proved"), "{name}: {all:?}");
    }

    edit(
        &pkg.join("src/kvstore.proof.mkt"),
        "ensures match history {\n        Some(n) => n.key@ == k && n.rest == before.undo",
        "ensures match history {\n        Some(n) => n.key@ != k && n.rest == before.undo",
    );
    let wrong = k(&pkg, &["prove", "--native-proofs", "--item", item]);
    assert_eq!(wrong.code, 1, "{}", wrong.summary());
    let all = goals(&wrong);
    assert_eq!(all.len(), 1, "{all:?}");
    assert_eq!(all[0].id, "kvstore::pushed_lookup#d.lemma.1");
    assert_eq!(all[0].status, "open");
}

#[test]
fn kvstore_undo_restores_the_recorded_lookup() {
    let (_d, pkg) = acceptance_copy("kvstore", &[]);
    let item = "main::undo_restores_the_previous_view";
    // Check each lemma used by the caller, including the private history projections.
    for (name, count) in [
        ("main::inserted_lookup", 1),
        ("main::unchanged_lookup", 1),
        ("main::previous_lookup", 3),
        ("kvstore::restored_entry", 1),
        ("kvstore::same_entry", 3),
        ("kvstore::recorded_entry", 2),
        ("kvstore::undo_restores_lookup", 9),
        (item, 24),
    ] {
        let run = k(&pkg, &["prove", "--native-proofs", "--item", name]);
        assert_eq!(run.code, 0, "{}", run.summary());
        let all = goals(&run);
        assert_eq!(all.len(), count, "{name}: {all:?}");
        assert!(all.iter().all(|g| g.status == "proved"), "{name}: {all:?}");
    }

    // Only the successful undo branch changes. A failed second write has
    // its own assertion about the previous lookup.
    let source = pkg.join("src/main.mkt");
    let correct = r#"assert match first {
                        Ok(_) => view(s).get(b"k") == Some(b"1"@),
                        Err(_) => !view(s).contains_key(b"k"),
                    };"#;
    for wrong in [correct.replace("b\"1\"", "b\"2\""), correct.replace("!view", "view")] {
        edit(&source, correct, &wrong);
        let run = k(&pkg, &["prove", "--native-proofs", "--item", item]);
        assert_eq!(run.code, 1, "{}", run.summary());
        let all = goals(&run);
        assert_eq!(all.len(), 24, "{all:?}");
        let open: Vec<_> = all.iter().filter(|g| g.status != "proved").collect();
        assert_eq!(open.len(), 1, "{all:?}");
        assert_eq!(open[0].status, "open");
        assert_eq!(open[0].id, "main::undo_restores_the_previous_view#s20.assert.1");
        edit(&source, &wrong, correct);
    }
}

#[test]
fn kvstore_replays_each_origin_lemma_and_both_pushes() {
    let (_d, pkg) = acceptance_copy("kvstore", &[]);
    for (item, count) in [
        ("kvstore::replay_one", 1),
        ("kvstore::rollback_insert", 1),
        ("kvstore::rollback_delete", 1),
        ("kvstore::pushed_origin", 6),
        ("kvstore::inserted_origin", 10),
        ("kvstore::failed_put", 1),
        ("kvstore::successful_put", 1),
        ("kvstore::delete_result", 2),
        ("kvstore::kept_origin", 1),
        ("kvstore::popped_origin", 1),
    ] {
        let run = k(&pkg, &["prove", "--native-proofs", "--item", item]);
        assert_eq!(run.code, 0, "{}", run.summary());
        let all = goals(&run);
        assert_eq!(all.len(), count, "{item}: {all:?}");
        assert!(all.iter().all(|g| g.status == "proved"), "{item}: {all:?}");
    }
    for (item, count, site) in [
        ("kvstore::put", 75, "s73.postcondition.4"),
        ("kvstore::delete", 46, "s54.postcondition.2"),
    ] {
        let run = k(&pkg, &["prove", "--native-proofs", "--item", item]);
        assert_eq!(run.code, 0, "{}", run.summary());
        let all = goals(&run);
        assert_eq!(all.len(), count, "{item}: {all:?}");
        assert!(all.iter().all(|g| g.status == "proved"), "{item}: {all:?}");
        let id = format!("{item}#{site}");
        assert!(all.iter().any(|g| g.id == id), "missing {id}");
    }
}

#[test]
fn kvstore_undo_replays_the_history_and_return_refinements() {
    let (_d, pkg) = acceptance_copy("kvstore", &[]);
    let args = ["prove", "--native-proofs", "--item", "kvstore::undo"];
    let run = k(&pkg, &args);
    assert_eq!(run.code, 0, "{}", run.summary());
    let all = goals(&run);
    assert_eq!(all.len(), 23, "{all:?}");
    assert!(all.iter().all(|g| g.status == "proved"), "{all:?}");
    assert!(all.iter().any(|g| g.id == "kvstore::undo#s34.postcondition.3" && g.status == "proved"), "{}", run.summary());
    // Check both the history assertions and the aggregate invariants on every path.
    for (class, count) in [("assert", 3), ("refinement", 7)] {
        let selected: Vec<_> = all.iter().filter(|g| g.class == class).collect();
        assert_eq!(selected.len(), count, "{}", run.summary());
        assert!(selected.iter().all(|g| g.status == "proved"), "{selected:?}");
    }
    let code = pkg.join("src/kvstore.mkt");
    edit(&code, "assert s.undo == old(s).undo;", "assert s.undo != old(s).undo;");
    let wrong = k(&pkg, &args);
    assert_eq!(wrong.code, 1, "{}", wrong.summary());
    let changed = line_of(&code, "assert s.undo != old(s).undo;");
    assert!(goals(&wrong).iter().any(|g| {
        g.class == "assert" && g.line == changed && g.status == "open"
    }), "{}", wrong.summary());
}

/// A failed operation must leave exactly one copy of each original entry
/// and must not consume or add a history node. A retry exposes either error.
#[test]
fn kvstore_colliding_keys_survive_rollback_and_each_allocation_failure() {
    use makoto_interp::{AllocFailure, Interpreter};
    let (_d, path) = acceptance_copy("kvstore", &[]);
    std::fs::write(
        path.join("src/main.mkt"),
        include_bytes!("fixtures/kvstore_collisions.mkt"),
    ).unwrap();
    // The original harness's lemmas refer to imports specific to that file.
    std::fs::remove_file(path.join("src/main.proof.mkt")).unwrap();
    let pkg = kamotsu::load(&path).unwrap();
    let run = |fault, retries| {
        let entry = Interpreter::new(pkg.program()).unwrap()
            .with_alloc_failure(fault)
            .run_entry(&mut std::io::sink()).unwrap();
        let result = entry.run;
        assert_eq!(entry.exit_status, Some(retries), "{fault:?}: {result:?}");
        assert!(result.contracts_ok() && result.unknown.is_empty()
            && result.conformance.is_empty() && result.dropped_records == 0,
            "{fault:?}: {result:?}");
        result.allocations
    };
    let attempts = run(AllocFailure::Never, 0);
    assert!(attempts > 0);
    for index in 0..attempts {
        run(AllocFailure::At(index), 1);
    }
}

/// Exercise the contracts independently of proof search. An incorrect
/// second push can preserve the empty origin while losing the first value.
#[test]
fn kvstore_checks_the_saved_value_and_preserves_history_on_allocation_failure() {
    use makoto_interp::{AllocFailure, CheckClass, Interpreter};
    let (_d, path) = acceptance_copy("kvstore", &[]);
    let pkg = kamotsu::load(&path).unwrap();
    let interpreter = Interpreter::new(pkg.program()).unwrap();
    let tests = interpreter.run_tests(&mut std::io::sink()).unwrap();
    assert!(tests.constants.ok());
    assert_eq!(tests.tests.len(), 3);
    let mut attempts = 0;
    for test in tests.tests {
        assert!(test.passed() && test.run.unknown.is_empty(), "{test:?}");
        attempts = attempts.max(test.run.allocations);
    }
    let examples = interpreter.run_examples(&mut std::io::sink()).unwrap();
    // Linked examples must not mask lost coverage in the store or vice versa.
    for (module, minimum) in [("kvstore", 13), ("string", 12), ("collections", 9)] {
        let count = examples.examples.iter().filter(|e| e.name.module == module).count();
        assert!(count >= minimum, "{module} has only {count} examples");
    }
    // A positive example checks that the contract permits an outcome.
    // Also observe that exact result and the stated mutable arguments.
    // The failed push is reachable only when reservation fails.
    let failed = Interpreter::new(pkg.program()).unwrap()
        .with_alloc_failure(AllocFailure::At(0))
        .run_examples(&mut std::io::sink()).unwrap();
    assert_eq!(examples.examples.len(), failed.examples.len());
    let mut saw_failed_push = false;
    for (example, fault) in examples.examples.iter().zip(&failed.examples) {
        assert_eq!(example.name, fault.name);
        for run in [example, fault] {
            assert!(run.passed() && run.run.as_ref().is_some_and(|r| r.unknown.is_empty()), "{run:?}");
        }
        let spec = &pkg.program().examples[example.index];
        if spec.positive {
            if example.stated_outcome_matches == Some(false) {
                let callee = &pkg.program().fns[spec.callee.index()].name;
                assert!(callee.module == "kvstore" && callee.name == "push_byte", "{example:?}");
                assert_eq!(fault.stated_outcome_matches, Some(true), "{fault:?}");
                saw_failed_push = true;
            } else {
                assert_eq!(example.stated_outcome_matches, Some(true), "{example:?}");
            }
        }
    }
    assert!(saw_failed_push, "missing the failed reservation example");
    assert!(attempts > 0);
    for index in 0..attempts {
        let run = Interpreter::new(pkg.program()).unwrap()
            .with_alloc_failure(AllocFailure::At(index))
            .run_tests(&mut std::io::sink()).unwrap();
        assert_eq!(run.tests.len(), 3);
        for test in run.tests {
            assert!(test.passed() && test.run.unknown.is_empty(), "allocation {index}: {test:?}");
        }
    }

    edit(&path.join("src/kvstore.mkt"), "key: recorded, prev: prev,", "key: recorded, prev: None,");
    let mutant = kamotsu::load(&path).unwrap();
    let run = Interpreter::new(mutant.program()).unwrap().run_tests(&mut std::io::sink()).unwrap();
    let undo = run.tests.iter().find(|t| t.name.name == "undo_restores_the_previous_view").unwrap();
    assert!(undo.run.violations.iter().any(|c| {
        c.id.item.module == "kvstore" && c.id.item.name == "put"
            && c.id.class == CheckClass::Postcondition && c.id.ordinal == 5
    }), "{undo:?}");
}

/// A failed insertion of a fresh key can preserve both the empty map and
/// the origin while adding a spurious undo step. Only the history changes.
#[test]
fn kvstore_failed_growth_cannot_record_an_undo_step() {
    use makoto_interp::{AllocFailure, CheckClass, Interpreter};
    let (_d, path) = acceptance_copy("kvstore", &[]);
    edit(&path.join("src/kvstore.mkt"), "return failure;", "push_node(&mut s, b); return failure;");
    let pkg = kamotsu::load(&path).unwrap();
    let first_write = |fault| {
        Interpreter::new(pkg.program()).unwrap().with_alloc_failure(fault)
            .run_tests(&mut std::io::sink()).unwrap().tests.into_iter()
            .find(|t| t.name.name == "put_then_get_returns_the_value").unwrap()
    };
    let baseline = first_write(AllocFailure::Never);
    assert!(baseline.passed() && baseline.run.unknown.is_empty(), "{baseline:?}");
    let mut caught = false;
    for index in 0..baseline.run.allocations {
        let test = first_write(AllocFailure::At(index));
        assert!(test.run.unknown.is_empty(), "{index}: {test:?}");
        for violation in &test.run.violations {
            let id = &violation.id;
            assert!(id.item.module == "kvstore" && id.item.name == "put"
                && id.class == CheckClass::Postcondition && id.ordinal == 6, "{index}: {test:?}");
            caught = true;
        }
    }
    assert!(caught, "adding an undo step on allocation failure escaped the put contract");
}

/// Dropping the entire history can leave the right bytes in the table on
/// both paths. A single-entry history also hides the wrong tail on success.
#[test]
fn kvstore_undo_distinguishes_the_saved_tail_from_the_original_head() {
    use makoto_interp::{AllocFailure, CheckClass, Interpreter};
    for (assignment, history_clause) in [
        ("s.undo = mem_replace(&mut (*node).rest, None);", 4),
        ("s.undo = Some(node);", 5),
    ] {
        let (_d, path) = acceptance_copy("kvstore", &[]);
        // Scope the mutation to undo. push_node also installs Some(node).
        let file = path.join("src/kvstore.mkt");
        let code = std::fs::read_to_string(&file).unwrap();
        let (_, undo) = code.split_once("pub fn undo(").unwrap();
        assert_eq!(undo.matches(assignment).count(), 1);
        edit(&file, undo, &undo.replace(assignment, "s.undo = None;"));
        let pkg = kamotsu::load(&path).unwrap();
        let check = |fault| {
            let tests = Interpreter::new(pkg.program()).unwrap().with_alloc_failure(fault)
                .run_tests(&mut std::io::sink()).unwrap();
            let test = tests.tests.into_iter().find(|t| t.name.name == "undo_restores_the_previous_view").unwrap();
            let run = &test.run;
            assert!(run.unknown.is_empty() && run.domain_violations.is_empty()
                && run.conformance.is_empty() && run.dropped_records == 0, "{run:?}");
            if !test.passed() {
                // The origin and the relevant history clause fail. The result
                // and the map contents must still satisfy the first two clauses.
                let failed: Vec<_> = run.violations.iter().map(|v| &v.id)
                    .filter(|id| id.item.module == "kvstore" && id.item.name == "undo"
                        && id.class == CheckClass::Postcondition)
                    .map(|id| id.ordinal).collect();
                assert_eq!(failed, [3, history_clause], "{fault:?}: {test:?}");
            }
            (run.allocations, !test.passed())
        };
        let (attempts, failed) = check(AllocFailure::Never);
        assert_eq!(failed, history_clause == 4);
        if history_clause == 5 {
            let mut caught = false;
            for index in 0..attempts {
                caught |= check(AllocFailure::At(index)).1;
            }
            assert!(caught, "failed restoration silently discarded the head");
        }
    }
}

/// Run the actual demo entry point. In particular, a failed read after
/// deletion must print the error and stop before undo, even on a missing key.
#[test]
fn kvstore_demo_reports_each_allocation_failure_and_stops() {
    use makoto_interp::{AllocFailure, Interpreter};
    let (_d, path) = acceptance_copy("kvstore", &[]);
    let pkg = kamotsu::load(&path).unwrap();
    let check = |fault, attempts, status, expected: &[u8]| {
        let mut output = Vec::new();
        let entry = Interpreter::new(pkg.program()).unwrap().with_alloc_failure(fault)
            .run_entry(&mut output).unwrap();
        let run = &entry.run;
        assert!(run.contracts_ok() && run.unknown.is_empty() && run.conformance.is_empty()
            && run.dropped_records == 0, "{fault:?}: {entry:?}");
        assert_eq!(entry.exit_status, Some(status), "{fault:?}");
        assert_eq!(run.allocations, attempts, "{fault:?}");
        assert_eq!(output, expected, "{fault:?}");
        assert_eq!(run.output, output, "{fault:?}");
        assert!(run.stderr.is_empty(), "{fault:?}: {:?}", run.stderr);
    };
    for n in 0..=28 {
        let (attempts, status, expected) = demo_outcome(n);
        let fault = if n == 0 { AllocFailure::Never } else { AllocFailure::At(n - 1) };
        check(fault, attempts, status, expected);
    }
}

// As in --alloc-fail-at, the first allocation is 1. Use 0 for a clean run.
fn demo_outcome(n: u64) -> (u64, u8, &'static [u8]) {
    let output: &[u8] = match n {
        0 => return (28, 0, b"green\n-\ngreen\n"),
        1..=15 => b"",                           // put twice
        16..=17 => b"out of memory\n",           // first read
        18..=20 => b"green\n",                   // delete
        21 => b"green\nout of memory\n",         // read after delete
        22..=26 => b"green\n-\n",                // undo
        27..=28 => b"green\n-\nout of memory\n", // read after undo
        _ => unreachable!(),
    };
    (n, 1, output)
}

/// Instrument only the generated translation unit. The standalone process
/// allocator uses calloc for both fresh allocations and growth. Check the
/// count too, so a change to that implementation cannot skip fault injection.
#[test]
fn kvstore_demo_matches_compiled_allocation_failures() {
    use makoto_cgen::{emit_c, Mode};
    use std::{fs, process::Command};
    let (dir, path) = acceptance_copy("kvstore", &[]);
    let pkg = kamotsu::load(&path).unwrap();
    let harness = r#"
#include <stdlib.h>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#include <stdio.h>
#endif
static unsigned attempts, fail_at;
static void *try_calloc(size_t n, size_t size) {
    if (++attempts == fail_at) return NULL;
    return calloc(n, size);
}
#define calloc try_calloc
#define main run_demo
#include "store.c"
#undef main
#undef calloc

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    fail_at = (unsigned)atoi(argv[1]);
#ifdef _WIN32
    // Match the release runtime's byte-oriented output, including lone LF.
    if (_setmode(_fileno(stdout), _O_BINARY) < 0) return 4;
#endif
    int status = run_demo();
    return attempts == (unsigned)atoi(argv[2]) ? status : 3;
}
"#;
    fs::write(dir.path().join("fault.c"), harness).unwrap();
    for mode in [Mode::Checked, Mode::Release] {
        fs::write(dir.path().join("store.c"), emit_c(pkg.program(), mode).unwrap()).unwrap();
        #[cfg(windows)]
        let mut cc = {
            let mut clang = Command::new(r"C:\Program Files\LLVM\bin\clang.exe");
            clang.arg(format!("--target={}-pc-windows-msvc", std::env::consts::ARCH)).arg("-fuse-ld=lld");
            clang
        };
        #[cfg(not(windows))]
        let mut cc = Command::new("cc");
        let executable = format!("demo{}", std::env::consts::EXE_SUFFIX);
        let cc = cc
            .current_dir(dir.path())
            .args(["-std=c11", "-O2", "fault.c", "-o", &executable])
            .output()
            .unwrap();
        assert!(cc.status.success(), "{mode:?}: {}", String::from_utf8_lossy(&cc.stderr));
        for n in 0..=28 {
            let (attempts, status, expected) = demo_outcome(n);
            let out = Command::new(dir.path().join(&executable))
                .args([n.to_string(), attempts.to_string()])
                .output()
                .unwrap();
            assert_eq!(out.status.code(), Some(i32::from(status)), "{mode:?} {n}: {out:?}");
            assert_eq!(out.stdout, expected, "{mode:?} {n}");
            assert!(out.stderr.is_empty(), "{mode:?} {n}: {out:?}");
        }
    }
}

/// 09 §7 item 5: `kvstore` passes with allocation failure injected at every allocation
/// index of its tests.
#[test]
#[ignore = "enabled by lane L9: repeat the full CLI proof check for each allocation failure"]
fn kvstore_survives_every_allocation_failure() {
    use makoto_interp::{AllocFailure, Interpreter};
    let (_d, pkg) = acceptance_copy("kvstore", &[]);
    let source = kamotsu::load(&pkg).unwrap();
    // A successful exit alone would also pass if the CLI ignored the flag.
    // Compare each case with the zero-based interpreter API, including which
    // outcomes were observed and how far each allocation sequence ran.
    let check = |cli: &Run, fault: AllocFailure| {
        let interp = Interpreter::new(source.program()).unwrap().with_alloc_failure(fault);
        let tests = interp.run_tests(&mut std::io::sink()).unwrap();
        let examples = interp.run_examples(&mut std::io::sink()).unwrap();
        let cases = passed_cases(cli, "interpreter");
        assert_eq!(cases.len(), tests.tests.len() + examples.examples.len(), "{fault:?}");
        let mut attempts = 0;
        let mut compare = |kind: &str, name: String, allocations: u64, matched: Option<bool>| {
            let row = cli.messages.iter().find(|m| {
                m["mode"] == "interpreter" && m["kind"] == kind && m["name"] == name
            }).unwrap_or_else(|| panic!("{fault:?}: missing {kind} {name}"));
            assert_eq!(row["allocations"], allocations, "{fault:?}: {row}");
            assert_eq!(row["stated_outcome_matches"].as_bool(), matched, "{fault:?}: {row}");
            attempts = attempts.max(allocations);
        };
        for t in tests.tests {
            compare("test", t.name.to_string(), t.run.allocations, None);
        }
        for e in examples.examples {
            compare("example", e.name.to_string(), e.run.unwrap().allocations, e.stated_outcome_matches);
        }
        attempts
    };
    let baseline = k(&pkg, &["test"]);
    assert_eq!(baseline.code, 0, "{}", baseline.summary());
    // The allocation counter resets for every independent interpreter run.
    let attempts = check(&baseline, AllocFailure::Never);
    assert!(attempts > 0);
    for n in 1..=attempts {
        let r = k(&pkg, &["test", "--alloc-fail-at", &n.to_string()]);
        assert_eq!(r.code, 0, "test --alloc-fail-at {n}: {}", r.summary());
        check(&r, AllocFailure::At(n - 1));
    }
}

// ---- 6. fees ---------------------------------------------------------------------------------

#[test]
#[ignore = "enabled by lane L11: requires native release tools for fees"]
fn fees_passes() {
    passes_end_to_end("fees");
}

#[test]
fn fees_rejects_a_u64_product() {
    let (_d, pkg) = mutated(&FEES_U64_PRODUCT);
    let line = line_of(&pkg.join("src/fees.mkt"), "    (s.overage * diff) as u128");
    open_exactly(&pkg, &[open(Item::Is("payment_fee"), "overflow", "src/fees.mkt", line)]);
}

#[test]
fn fees_rejects_additivity_of_collected_amounts() {
    let (_d, pkg) = mutated(&FEES_COLLECTED_ADDITIVE);
    let line = line_of(&pkg.join("src/main.mkt"), FEES_COLLECTED_ADDITIVE.to);
    let item = Item::Is("splitting_preserves_scheduled_fee_but_waivers_apply_per_charge");
    open_exactly(&pkg, &[open(item, "assert", "src/main.mkt", line)]);
}

// ---- 7. echo ---------------------------------------------------------------------------------

#[test]
#[ignore = "enabled by lane L11: requires the host native release tools for echo"]
fn echo_passes() {
    require(&[&NATIVE_RELEASE_TOOLS]);
    passes_end_to_end("echo");
}

/// Check the complete package and its linked framer without starting a listener.
#[test]
fn echo_proves_and_runs_without_lean() {
    proves_and_runs_without_lean("echo", 4, 14);
}

/// All four implementation changes used to pass under the unchanged public
/// specification. Check the regenerated postcondition, including the dependency.
#[test]
fn echo_rejects_review_mutations() {
    let (_baseline, original) = acceptance_copy("echo", &["net"]);
    let good = k(&original, &["check"]);
    assert_eq!(good.code, 0, "{}", good.summary());
    let review = good.record("check").unwrap()["review_digest"].as_str().unwrap();
    let source = std::fs::read_to_string(original.join("src/main.mkt")).unwrap();
    let start = source.find("    let mut sent: usize = 0;").unwrap();
    let body = &source[start..start + source[start..].find("\n}").unwrap()];
    for (file, from, to, item) in [
        ("net/src/lines.mkt", "    let mut i: usize = 0;",
         "    if limit > 0 && data.len() > 0 && data[0] == 120 { return 0; }\n    let mut i: usize = 0;",
         "lines::frame"),
        ("echo/src/echo.mkt", "    let mut v: u32 = 0;",
         "    if digits.len() == 2 { return None; }\n    let mut v: u32 = 0;", "echo::parse_port"),
        ("echo/src/echo.mkt", "if candidate <= r { candidate } else { r }",
         "if candidate <= r { candidate } else { 0 }", "echo::record"),
        ("echo/src/main.mkt", body, "    0", "main::send_all"),
    ] {
        let (directory, package) = acceptance_copy("echo", &["net"]);
        edit(&directory.path().join(file), from, to);
        let result = k(&package, &["check", "--expect-review", review]);
        assert_eq!(result.code, 1, "{item}: {}", result.summary());
        assert!(result.messages_of("K0201").iter().any(|message| {
            message.contains(&format!("{item}#")) && message.contains(".postcondition.")
        }), "{item}: {}", result.summary());
    }
}

#[test]
fn echo_rejects_send_under_lock() {
    let (_d, pkg) = mutated(&ECHO_SEND_UNDER_LOCK);
    let line = line_of(&pkg.join("src/main.mkt"), "let echoed: i64 = os_send(");
    refused_by_front_end(&pkg, "E0702", line);
}

#[test]
#[ignore = "enabled by lane L11: requires the host native release tools for the partial policy check"]
fn echo_rejected_by_a_strict_partial_policy() {
    require(&[&NATIVE_RELEASE_TOOLS]);
    let (d, pkg) = acceptance_copy("echo", &["net"]);
    let r = k(&pkg, &["build", "--release", "--unreviewed"]);
    assert_eq!(r.code, 0, "build --release: {}", r.summary());
    // The release binds Kotowari.toml as an input. Keep the verifier's policy
    // outside that source tree so the check reaches the partial-function rule.
    let original = pkg.join(ECHO_STRICT_PARTIAL.file);
    let strict = d.path().join("strict.toml");
    std::fs::copy(&original, &strict).unwrap();
    edit(&strict, ECHO_STRICT_PARTIAL.from, ECHO_STRICT_PARTIAL.to);
    let (ofuda, binary) = released_executable(&pkg, "echo");
    let verify = || k(&pkg, &["verify", "--unreviewed", "--policy", strict.to_str().unwrap(),
                               ofuda.to_str().unwrap(), binary.to_str().unwrap()]);
    let v = verify();
    assert_eq!(v.code, 1, "verify: {}", v.summary());
    assert!(v.has_error("O0922"), "verify: {}", v.summary());
    assert_ne!(v.record("verify").map(|r| r["outcome"].clone()), Some(serde_json::json!("accepted")), "{}", v.summary());

    // Replacing the packaged policy must instead fail the source comparison.
    std::fs::copy(&strict, &original).unwrap();
    let changed = verify();
    assert_eq!(changed.code, 1, "{}", changed.summary());
    assert!(changed.has_error("O0701") && !changed.has_error("O0922"), "{}", changed.summary());
}

/// 09 §7 item 7: two release builds of `echo` are byte-identical (the Linux recipes are
/// where the spec requires it; on this host the test compares the host recipe's builds).
#[test]
#[ignore = "enabled by lane L10b: reproducible runtime archive (also L10a, L11)"]
fn echo_release_is_reproducible() {
    require(&[&NATIVE_RELEASE_TOOLS]);
    let mut builds = Vec::new();
    for _ in 0..2 {
        let (_d, pkg) = acceptance_copy("echo", &["net"]);
        let (ofuda, binary) = released_and_verified(&pkg, "echo", "Kotowari.toml");
        let lock = std::fs::read(pkg.join("Kamotsu.lock")).unwrap();
        let evidence: std::collections::BTreeMap<_, _> = std::fs::read_dir(ofuda.with_extension("evidence"))
            .unwrap()
            .map(|entry| {
                let file = entry.unwrap();
                (file.file_name(), std::fs::read(file.path()).unwrap())
            })
            .collect();
        assert!(!evidence.is_empty(), "echo published no witnesses");
        builds.push((lock, std::fs::read(binary).unwrap(), std::fs::read(ofuda).unwrap(), evidence));
    }
    assert!(builds[0] == builds[1], "two release builds of echo differ");
}

/// The release of `echo` serves a loopback client: two framed lines come back in order and
/// a partial line does not. (`ECHO_LIMIT=1` makes `main` exit after one connection.)
#[test]
#[ignore = "enabled by lane L10b: requires the host native release tools and loopback"]
fn echo_serves_a_loopback_client() {
    use std::io::{Read, Write};
    require(&[&NATIVE_RELEASE_TOOLS]);
    let (_d, pkg) = acceptance_copy("echo", &["net"]);
    let r = k(&pkg, &["build", "--release", "--unreviewed"]);
    assert_eq!(r.code, 0, "build --release: {}", r.summary());
    let port = std::net::TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap().port();
    let (_, binary) = released_executable(&pkg, "echo");
    let mut server = std::process::Command::new(binary)
        .env("ECHO_PORT", port.to_string())
        .env("ECHO_LIMIT", "1")
        .spawn()
        .unwrap();
    let mut stream = None;
    for _ in 0..100 {
        match std::net::TcpStream::connect(("127.0.0.1", port)) {
            Ok(s) => {
                stream = Some(s);
                break;
            }
            Err(_) => std::thread::sleep(std::time::Duration::from_millis(50)),
        }
    }
    let mut s = stream.expect("echo listens");
    s.set_read_timeout(Some(std::time::Duration::from_secs(10))).unwrap();
    let mut trace = echo_trace::Trace::default();
    for part in [b"on".as_slice(), b"e\ntwo\nthr"] {
        s.write_all(part).unwrap();
        trace.receive(part).unwrap();
    }
    // Half-close and read through EOF. Checking only the first eight bytes
    // would miss duplicate replies or an echoed incomplete trailing line.
    s.shutdown(std::net::Shutdown::Write).unwrap();
    let mut buf = [0u8; 3];
    loop {
        let n = s.read(&mut buf).unwrap();
        if n == 0 {
            break;
        }
        trace.sent(&buf[..n]).unwrap();
    }
    trace.close(echo_trace::Stop::Eof).unwrap();
    drop(s);
    let status = server.wait().unwrap();
    assert_eq!(status.code(), Some(0));
}

// ---- 09 §7 items 5 and 6, per package ----------------------------------------------------------

#[test]
#[ignore = "enabled by lane L10a: requires the Xcode tools with AddressSanitizer and ThreadSanitizer"]
fn amount_native_and_sanitized() {
    native_agrees_and_sanitizers_clean("amount");
}

#[test]
#[ignore = "enabled by lane L10a: requires the Xcode tools with AddressSanitizer and ThreadSanitizer"]
fn split_native_and_sanitized() {
    native_agrees_and_sanitizers_clean("split");
}

#[test]
#[ignore = "enabled by lane L10a: requires the Xcode tools with AddressSanitizer and ThreadSanitizer"]
fn sorted_native_and_sanitized() {
    native_agrees_and_sanitizers_clean("sorted");
}

#[test]
#[ignore = "enabled by lane L10a: dispatch enums and closures (also L3, L9, L10b, L12)"]
fn router_native_and_sanitized() {
    native_agrees_and_sanitizers_clean("router");
}

#[test]
#[ignore = "enabled by lane L10a: requires Xcode with AddressSanitizer and ThreadSanitizer"]
fn kvstore_native_and_sanitized() {
    native_agrees_and_sanitizers_clean("kvstore");
}

#[test]
#[ignore = "enabled by lane L10a: requires Xcode with AddressSanitizer and ThreadSanitizer"]
fn fees_native_and_sanitized() {
    native_agrees_and_sanitizers_clean("fees");
}

#[test]
#[ignore = "enabled by lane L10b: scheduler seeds and ThreadSanitizer builds (also L10a, L9, L12)"]
fn echo_native_and_sanitized() {
    native_agrees_and_sanitizers_clean("echo");
}

// ---- inventory (runs today) ---------------------------------------------------------------------

const SOURCE: &str = include_str!("services_acceptance.rs");

/// Every mutant's anchor occurs exactly once in its file, so that the rejection tests edit
/// what they mean to.
#[test]
fn mutant_anchors_occur_once() {
    for m in MUTANTS {
        let path = acceptance(m.package).join(m.file);
        let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        assert_eq!(text.matches(m.from).count(), 1, "{}: the anchor {:?} must occur exactly once", path.display(), m.from);
        assert!(!text.contains(m.to) || m.to.is_empty(), "{}: the replacement is already present", path.display());
    }
    // Every rejection fixture of the table is driven by a test.
    for name in ["AMOUNT_PLUS", "SPLIT_OVERLAP", "SORTED_WEAK_CMP", "SORTED_NO_TRANS", "ROUTER_STATUS_ZERO", "KVSTORE_NO_RESERVE", "KVSTORE_WRONG_BYTE", "FEES_U64_PRODUCT", "FEES_COLLECTED_ADDITIVE", "ECHO_SEND_UNDER_LOCK", "ECHO_STRICT_PARTIAL"] {
        assert!(SOURCE.matches(name).count() >= 3, "mutant {name} is defined but not driven");
    }
}

/// The `example` statements of a `.spec.mkt` file, joined across lines.
fn examples(spec: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut current: Option<String> = None;
    for line in spec.lines() {
        let t = line.trim();
        if current.is_none() && t.starts_with("example ") {
            current = Some(String::new());
        }
        if let Some(c) = current.as_mut() {
            c.push_str(t);
            c.push(' ');
            if t.ends_with(';') {
                out.push(current.take().unwrap());
            }
        }
    }
    out
}

/// The callee of an example: the last path segment before the first `(`.
fn callee(example: &str) -> &str {
    let call = &example["example ".len()..];
    let head = &call[..call.find('(').unwrap_or(call.len())];
    head.rsplit("::").next().unwrap_or(head).trim()
}

/// ch. 06 §4 and ch. 05 §5: every public exec function declared in a `.spec.mkt` has a
/// positive example (`admits`, `==`, or a unit call) and a negative one (`forbids` or `!=`).
#[test]
fn every_public_function_has_both_examples() {
    let mut checked = 0;
    for (name, extra) in PACKAGES.iter().map(|(n, d)| (*n, *d)) {
        for package in std::iter::once(name).chain(extra.iter().copied()) {
            let src = acceptance(package).join("src");
            for e in std::fs::read_dir(&src).unwrap() {
                let path = e.unwrap().path();
                if !path.to_string_lossy().ends_with(".spec.mkt") {
                    continue;
                }
                let text = std::fs::read_to_string(&path).unwrap();
                let ex = examples(&text);
                for line in text.lines() {
                    let t = line.trim_start();
                    let Some(rest) = t.strip_prefix("pub fn ") else { continue };
                    let f: String = rest.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect();
                    let mine: Vec<&String> = ex.iter().filter(|x| callee(x) == f).collect();
                    let negative = mine.iter().filter(|x| x.contains(" != ") || x.contains(" forbids ")).count();
                    let positive = mine.len() - negative;
                    assert!(positive >= 1, "{}: `{f}` has no positive example", path.display());
                    assert!(negative >= 1, "{}: `{f}` has no negative example", path.display());
                    checked += 1;
                }
            }
        }
    }
    assert!(checked >= 20, "only {checked} public functions found");
}

/// Each package has a 0.2 manifest under `makoto-linear/4` with the strict verification
/// table, a harness `main` and `#[test]`s, and a verifier policy that allows exactly the
/// effects its manifest grants (and `allow_partial = true` for `echo` only).
#[test]
fn every_package_follows_the_conventions() {
    for (name, _) in PACKAGES {
        let dir = acceptance(name);
        let manifest = std::fs::read_to_string(dir.join("Kamotsu.toml")).unwrap();
        for needle in ["makoto = \"0.2.0\"", "proof_profile = \"makoto-linear/4\"", "allow_unproven_assumptions = false", "functional_correctness = \"required\""] {
            assert!(manifest.contains(needle), "{name}: Kamotsu.toml lacks {needle}");
        }
        assert!(manifest.contains(&format!("name = \"{name}\"")), "{name}: package name");
        let main = std::fs::read_to_string(dir.join("src/main.mkt")).unwrap();
        assert!(main.contains("fn main()"), "{name}: no harness main");
        assert!(main.matches("#[test]").count() >= 2, "{name}: fewer than two #[test]s");
        let granted: std::collections::BTreeSet<String> = manifest
            .split("[capabilities]")
            .nth(1)
            .unwrap_or("")
            .lines()
            .take_while(|l| !l.starts_with('['))
            .filter_map(|l| l.split_once('=').filter(|(_, v)| v.trim() == "true").map(|(k, _)| k.trim().to_string()))
            .collect();
        let policy = std::fs::read_to_string(dir.join("Kotowari.toml")).unwrap_or_else(|_| panic!("{name}: no Kotowari.toml"));
        let allow_line = policy.lines().find(|l| l.starts_with("allow = [")).unwrap_or_else(|| panic!("{name}: no allow list"));
        let allowed: std::collections::BTreeSet<String> = allow_line["allow = [".len()..]
            .trim_end_matches(']')
            .split(',')
            .map(|s| s.trim().trim_matches('"').to_string())
            .filter(|s| !s.is_empty())
            .collect();
        assert_eq!(allowed, granted, "{name}: the policy must allow exactly the granted effects");
        assert_eq!(policy.contains("allow_partial = true"), name == "echo", "{name}: allow_partial");
        assert_eq!(main.contains("partial fn main"), name == "echo", "{name}: partial main");
    }
}

/// The ignored tests name their lane in the fixed form.
#[test]
fn ignored_tests_name_their_lane() {
    let lanes = assert_lane_reasons(SOURCE);
    // All seven source packages run by default. The exhaustive CLI fault
    // sweep and the host toolchain checks have separate lanes.
    let expected = ["L9", "L10a", "L10b", "L11"];
    assert_eq!(lanes, expected.into_iter().map(String::from).collect());
}

/// Every test that `examples/0.2/DEFINITION-OF-DONE.md` names (as `path::function`) exists.
#[test]
fn definition_of_done_names_existing_tests() {
    let checklist = std::fs::read_to_string(repo().join("examples/0.2/DEFINITION-OF-DONE.md")).unwrap();
    let mut named = 0;
    for token in checklist.split('`') {
        let Some((path, function)) = token.split_once(".rs::") else { continue };
        let file = repo().join(format!("{path}.rs"));
        let source = std::fs::read_to_string(&file).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
        assert!(source.contains(&format!("fn {function}(")), "{}: no test `{function}`", file.display());
        named += 1;
    }
    assert!(named >= 40, "only {named} tests named");
    for item in 1..=14 {
        assert!(checklist.contains(&format!("\n| {item} |")) || checklist.contains(&format!("\n| {item}a |")), "item {item} is missing");
    }
}
