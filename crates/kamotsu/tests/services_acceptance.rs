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
//! mutant anchors today; the end-to-end tests are ignored until the lanes that implement
//! the features each package uses have landed (the lane named first is the last expected
//! to merge; the reason lists the others).

mod common;
mod services_common;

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
    from: "    if !vec_try_reserve(&mut v, 1) {\n        return Err(AllocError);\n    }\n",
    to: "",
};

/// fees: compute the overage product in `u64` → `overflow` open.
const FEES_U64_PRODUCT: Mutant = Mutant {
    package: "fees",
    file: "src/fees.mkt",
    from: "    (s.overage as u128) * (diff as u128)\n",
    to: "    (s.overage * diff) as u128\n",
};

/// echo: a lock body calling `os_send` → `E0702`.
const ECHO_SEND_UNDER_LOCK: Mutant = Mutant {
    package: "echo",
    file: "src/main.mkt",
    from: "        stats.with_lock(|st: &mut Stats| record(&mut st, got, put));\n",
    to: "        stats.with_lock(|st: &mut Stats| { let echoed: i64 = os_send(conn, &buf, 0, 1, 0); record(&mut st, got, put) });\n",
};

/// echo: verifying with `allow_partial = false` → policy refusal (an edit of the policy
/// file, not of the program).
const ECHO_STRICT_PARTIAL: Mutant = Mutant {
    package: "echo",
    file: "Kotowari.toml",
    from: "allow_partial = true\n",
    to: "allow_partial = false\n",
};

const MUTANTS: [&Mutant; 9] = [
    &AMOUNT_PLUS,
    &SPLIT_OVERLAP,
    &SORTED_WEAK_CMP,
    &SORTED_NO_TRANS,
    &ROUTER_STATUS_ZERO,
    &KVSTORE_NO_RESERVE,
    &FEES_U64_PRODUCT,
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

/// `kamotsu test --native` agrees with the interpreter for scheduler seeds 0 to 15, and the
/// AddressSanitizer and ThreadSanitizer builds are clean (09 §7 items 5 and 6).
fn native_agrees_and_sanitizers_clean(name: &str) {
    require(&[&NATIVE_TOOLS]);
    let (_d, pkg) = acceptance_copy(name, deps(name));
    for seed in 0..16 {
        let seed = seed.to_string();
        for args in [&["test", "--sched-seed", seed.as_str()][..], &["test", "--native", "--sched-seed", seed.as_str()]] {
            let r = k(&pkg, args);
            assert_eq!(r.code, 0, "{name}: {args:?}: {}", r.summary());
        }
    }
    let r = k(&pkg, &["test", "--native", "--sanitize"]);
    assert_eq!(r.code, 0, "{name}: test --native --sanitize: {}", r.summary());
    let all = format!("{}{}", String::from_utf8_lossy(&r.stdout), r.stderr);
    for report in ["AddressSanitizer", "LeakSanitizer", "ThreadSanitizer"] {
        assert!(!all.contains(report), "{name}: {report} reported:\n{all}");
    }
}

// ---- 1. amount -------------------------------------------------------------------------------

#[test]
#[ignore = "enabled by lane L6: rules version 2 for payload enums, `?` and break (also L2, L3 methods, L8, L11)"]
fn amount_passes() {
    passes_end_to_end("amount");
}

#[test]
#[ignore = "enabled by lane L6: rules version 2 for payload enums, `?` and break (also L2, L3, L8)"]
fn amount_rejects_a_leading_plus() {
    let (_d, pkg) = mutated(&AMOUNT_PLUS);
    open_exactly(&pkg, &[open_anywhere(Item::Is("parse"), "postcondition")]);
}

// ---- 2. split --------------------------------------------------------------------------------

#[test]
#[ignore = "enabled by lane L6: disjoint goals and list_splice write-back (also L2, L8, L11)"]
fn split_passes() {
    passes_end_to_end("split");
}

#[test]
#[ignore = "enabled by lane L6: disjoint goals and list_splice write-back (also L2, L8)"]
fn split_rejects_overlapping_halves() {
    let (_d, pkg) = mutated(&SPLIT_OVERLAP);
    let line = line_of(&pkg.join("src/split.mkt"), "merge_halves(&mut a[0..m + 1]");
    // The overlap also falsifies goals of `merge` that rely on the halves (the left one is
    // no longer sorted); none of another item may change.
    open_including(&pkg, &[open(Item::Is("merge"), "disjoint", "src/split.mkt", line)], &[Item::Is("merge")]);
}

// ---- 3. sorted -------------------------------------------------------------------------------

#[test]
#[ignore = "enabled by lane L3: generic instances and trait laws (also L6 impl_contract, L8, L10a, L11)"]
fn sorted_passes() {
    passes_end_to_end("sorted");
}

#[test]
#[ignore = "enabled by lane L6: impl_contract goals (also L3, L8)"]
fn sorted_rejects_a_weak_cmp() {
    let (_d, pkg) = mutated(&SORTED_WEAK_CMP);
    // The weakened clause leaves the trait's `ensures` unrefined. Goals of the generic
    // functions' `u64` instances must not change; any other collateral is in Key's items.
    let key = Item::Has(&["Key"]);
    open_including(&pkg, &[open_anywhere(Item::Has(&["Key as ", "Ord>::cmp"]), "impl_contract")], &[key]);
}

#[test]
#[ignore = "enabled by lane L3: impls must prove every trait lemma (E0431)"]
fn sorted_rejects_a_missing_law() {
    let (_d, pkg) = mutated(&SORTED_NO_TRANS);
    refused_with(&pkg, "E0431", "le_trans");
}

// ---- 4. router -------------------------------------------------------------------------------

#[test]
#[ignore = "enabled by lane L3: contracted function types and move closures (also L4 Vec, L6, L8, L10a, L11, L12)"]
fn router_passes() {
    passes_end_to_end("router");
}

#[test]
#[ignore = "enabled by lane L3: coercion goals in the dispatch function (also L4, L6, L8, L12)"]
fn router_rejects_a_status_zero_handler() {
    let (_d, pkg) = mutated(&ROUTER_STATUS_ZERO);
    let line = line_of(&pkg.join("src/router.mkt"), "    let teapot: Handler = move |q: &Request| -> Response");
    open_exactly(&pkg, &[open(Item::Has(&["{fn#", "}::call"]), "postcondition", "src/router.mkt", line)]);
}

// ---- 5. kvstore ------------------------------------------------------------------------------

#[test]
#[ignore = "enabled by lane L12: std HashMap and String (also L4 Box, L6, L8, L10a, L11)"]
fn kvstore_passes() {
    passes_end_to_end("kvstore");
}

#[test]
#[ignore = "enabled by lane L12: vec_push's `len < cap` precondition (also L4, L6, L8)"]
fn kvstore_rejects_push_without_reserve() {
    let (_d, pkg) = mutated(&KVSTORE_NO_RESERVE);
    let line = line_of(&pkg.join("src/kvstore.mkt"), "    vec_push(&mut v, b);");
    open_exactly(&pkg, &[open(Item::Is("push_byte"), "precondition", "src/kvstore.mkt", line)]);
}

/// 09 §7 item 5: `kvstore` passes with allocation failure injected at every allocation
/// index of its tests.
#[test]
#[ignore = "enabled by lane L9: allocation-failure injection (also L12, L4)"]
fn kvstore_survives_every_allocation_failure() {
    // SPEC-QUESTION: ch. 05 §11 gives `--alloc-fail-at N` but no way to learn how many
    // allocations a test run makes, so "every index" is approximated by 0 to 255, well
    // above what the tests of this package allocate.
    let (_d, pkg) = acceptance_copy("kvstore", &[]);
    for n in 0..256 {
        let n = n.to_string();
        let r = k(&pkg, &["test", "--alloc-fail-at", n.as_str()]);
        assert_eq!(r.code, 0, "test --alloc-fail-at {n}: {}", r.summary());
    }
}

// ---- 6. fees ---------------------------------------------------------------------------------

#[test]
#[ignore = "enabled by lane L8: 128-bit bounds under makoto-linear/4 (also L3 invariants, L6, L11)"]
fn fees_passes() {
    passes_end_to_end("fees");
}

#[test]
#[ignore = "enabled by lane L8: 128-bit bounds under makoto-linear/4 (also L3, L6)"]
fn fees_rejects_a_u64_product() {
    let (_d, pkg) = mutated(&FEES_U64_PRODUCT);
    let line = line_of(&pkg.join("src/fees.mkt"), "    (s.overage * diff) as u128");
    open_exactly(&pkg, &[open(Item::Is("payment_fee"), "overflow", "src/fees.mkt", line)]);
}

// ---- 7. echo ---------------------------------------------------------------------------------

#[test]
#[ignore = "enabled by lane L11: allow_partial and [runtime] (also L3, L4, L6, L8, L10a, L10b, L12)"]
fn echo_passes() {
    passes_end_to_end("echo");
}

#[test]
#[ignore = "enabled by lane L4: WithLock effect rule (E0702; also L3, L12)"]
fn echo_rejects_send_under_lock() {
    let (_d, pkg) = mutated(&ECHO_SEND_UNDER_LOCK);
    let line = line_of(&pkg.join("src/main.mkt"), "let echoed: i64 = os_send(");
    refused_by_front_end(&pkg, "E0702", line);
}

#[test]
#[ignore = "enabled by lane L11: [policy] allow_partial (O0922; also L4, L10a, L10b)"]
fn echo_rejected_by_a_strict_partial_policy() {
    let (_d, pkg) = acceptance_copy("echo", &["net"]);
    let r = k(&pkg, &["build", "--release"]);
    assert_eq!(r.code, 0, "build --release: {}", r.summary());
    edit(&pkg.join(ECHO_STRICT_PARTIAL.file), ECHO_STRICT_PARTIAL.from, ECHO_STRICT_PARTIAL.to);
    let v = k(&pkg, &["verify", "--policy", "Kotowari.toml", "target/release/echo.ofuda", "target/release/echo"]);
    assert_eq!(v.code, 1, "verify: {}", v.summary());
    assert!(v.has_error("O0922"), "verify: {}", v.summary());
    assert_ne!(v.record("verify").map(|r| r["outcome"].clone()), Some(serde_json::json!("accepted")), "{}", v.summary());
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
        let r = k(&pkg, &["build", "--release"]);
        assert_eq!(r.code, 0, "build --release: {}", r.summary());
        builds.push((std::fs::read(pkg.join("target/release/echo")).unwrap(), std::fs::read(pkg.join("target/release/echo.ofuda")).unwrap()));
    }
    assert!(builds[0] == builds[1], "two release builds of echo differ");
}

/// The release of `echo` serves a loopback client: two framed lines come back in order and
/// a partial line does not. (`ECHO_LIMIT=1` makes `main` exit after one connection.)
#[test]
#[ignore = "enabled by lane L10b: net and thread host operations (also L10a, L4, L12)"]
fn echo_serves_a_loopback_client() {
    use std::io::{Read, Write};
    require(&[&NATIVE_TOOLS]);
    let (_d, pkg) = acceptance_copy("echo", &["net"]);
    let r = k(&pkg, &["build", "--release"]);
    assert_eq!(r.code, 0, "build --release: {}", r.summary());
    let port = std::net::TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap().port();
    let mut server = std::process::Command::new(pkg.join("target/release/echo"))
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
    s.write_all(b"one\ntwo\nthr").unwrap();
    let mut got = vec![0u8; 8];
    s.read_exact(&mut got).unwrap();
    assert_eq!(got, b"one\ntwo\n");
    drop(s);
    let status = server.wait().unwrap();
    assert_eq!(status.code(), Some(0));
}

// ---- 09 §7 items 5 and 6, per package ----------------------------------------------------------

#[test]
#[ignore = "enabled by lane L10a: emission of 0.2 Core (also L9, L10b, L4 drop glue)"]
fn amount_native_and_sanitized() {
    native_agrees_and_sanitizers_clean("amount");
}

#[test]
#[ignore = "enabled by lane L10a: emission of 0.2 Core (also L9, L10b)"]
fn split_native_and_sanitized() {
    native_agrees_and_sanitizers_clean("split");
}

#[test]
#[ignore = "enabled by lane L10a: emission of generic instances (also L3, L9, L10b)"]
fn sorted_native_and_sanitized() {
    native_agrees_and_sanitizers_clean("sorted");
}

#[test]
#[ignore = "enabled by lane L10a: dispatch enums and closures (also L3, L9, L10b, L12)"]
fn router_native_and_sanitized() {
    native_agrees_and_sanitizers_clean("router");
}

#[test]
#[ignore = "enabled by lane L10a: Box and Vec drop glue (also L4, L9, L10b, L12)"]
fn kvstore_native_and_sanitized() {
    native_agrees_and_sanitizers_clean("kvstore");
}

#[test]
#[ignore = "enabled by lane L10a: 128-bit arithmetic (also L9, L10b)"]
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
    for name in ["AMOUNT_PLUS", "SPLIT_OVERLAP", "SORTED_WEAK_CMP", "SORTED_NO_TRANS", "ROUTER_STATUS_ZERO", "KVSTORE_NO_RESERVE", "FEES_U64_PRODUCT", "ECHO_SEND_UNDER_LOCK", "ECHO_STRICT_PARTIAL"] {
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
/// positive example (`==`, or a unit call) and a negative one (`!=`).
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
                    let negative = mine.iter().filter(|x| x.contains(" != ")).count();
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
    assert!(lanes.len() >= 6, "{lanes:?}");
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
