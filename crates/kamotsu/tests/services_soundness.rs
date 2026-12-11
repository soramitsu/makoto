//! The source-level soundness regression fixtures of the services profile
//! (`kotowari/09-services.md` §4, "Soundness regression fixtures"), end to end: one test per
//! row, each driving the real `kamotsu` pipeline on a minimal 0.2 package under
//! `tests/fixtures/services/<name>/` and asserting the stated outcome *and* the point of
//! refusal. The Core-level rows (S2-4, and the Core parts of S2-11, S2-14, S2-19 and S2-21)
//! are in `services_core.rs`; S2-22 is in `services_digests.rs`.
//!
//! Every fixture is a program that an unsound implementation would wrongly certify; its
//! header comment names the clause it exercises and why. The decisive line carries a
//! `// <- <outcome>` marker, which the tests locate, so that an edit of the fixture moves
//! the expected line with it. Outcomes:
//!
//! * front-end refusal: `check` and `build --release` fail with exactly the stated code,
//!   reported at the marked line;
//! * open obligation: the front end accepts, `prove` leaves exactly the stated obligations
//!   open (item, class and source line; everything else proved), and the release is
//!   refused with `K0301`;
//! * accepted: `check` and `prove` succeed with every obligation proved (and, where the
//!   row says so, the native run or the release and `verify` succeed).
//!
//! S2-33 and above are fixtures this lane proposes as spec additions; they attack the
//! ranked risks of the plan (§6) that the table of §4 leaves without a direct row.
//!
//! Nothing here can pass before the feature lanes land. Each test is
//! `#[ignore = "enabled by lane L<n>: <feature>"]`, naming the lane whose merge should
//! un-ignore it (the other lanes it needs are listed after the feature). The tests that
//! run today are the inventory checks at the end and S2-30, whose outcome is the 0.1
//! behaviour.

mod common;
mod services_common;

use common::*;
use services_common::*;

const MAIN: &str = "src/main.mkt";

fn main_rs(pkg: &std::path::Path) -> std::path::PathBuf {
    pkg.join(MAIN)
}

// ---- front-end refusals -----------------------------------------------------------------

fn refused(name: &str, code: &str) {
    let d = fixture_copy(name);
    let line = marked(d.path(), code);
    refused_by_front_end(d.path(), code, line);
}

#[test]
#[ignore = "enabled by lane L2: in-place bindings of payload enums (E0661)"]
fn s2_01_match_moves_borrowed_payload() {
    refused("s2_01_match_moves_borrowed_payload", "E0661");
}

#[test]
#[ignore = "enabled by lane L4: Box types and move tracking of heap values (E0650; also L2)"]
fn s2_11_box_used_after_move() {
    refused("s2_11_box_used_after_move", "E0650");
}

#[test]
#[ignore = "enabled by lane L2: path exclusion of loans (E0660; also L4 for Vec)"]
fn s2_12_vec_and_element_loan() {
    refused("s2_12_vec_and_element_loan", "E0660");
}

#[test]
#[ignore = "enabled by lane L4: WithLock effect rule (E0702; also L3 closures, L12 std::sync)"]
fn s2_13a_lock_body_uses_net() {
    refused("s2_13a_lock_body_uses_net", "E0702");
}

#[test]
#[ignore = "enabled by lane L4: spawn of borrowing closures (E0703; also L3 closures, L12 std::task)"]
fn s2_14_spawn_captures_borrow() {
    refused("s2_14_spawn_captures_borrow", "E0703");
}

#[test]
#[ignore = "enabled by lane L4: partial functions and the total-calls-partial rule (E0738)"]
fn s2_15a_total_calls_partial() {
    refused("s2_15a_total_calls_partial", "E0738");
}

#[test]
#[ignore = "enabled by lane L4: loop without decreases in a total function (E0737; also L2 loop)"]
fn s2_15b_loop_without_decreases() {
    refused("s2_15b_loop_without_decreases", "E0737");
}

#[test]
#[ignore = "enabled by lane L4: call cycles through function values (E0740; also L3 function types)"]
fn s2_19_cycle_through_fn_value() {
    refused("s2_19_cycle_through_fn_value", "E0740");
}

#[test]
#[ignore = "enabled by lane L4: Shared payloads are read-only (E0662)"]
fn s2_21_write_through_shared() {
    refused("s2_21_write_through_shared", "E0662");
}

#[test]
#[ignore = "enabled by lane L4: linear OS handles (E0665; also L12 std::net)"]
fn s2_25_stream_dropped_on_error_path() {
    refused("s2_25_stream_dropped_on_error_path", "E0665");
}

#[test]
#[ignore = "enabled by lane L3: monomorphisation limits (E0419)"]
fn s2_26_polymorphic_recursion() {
    refused("s2_26_polymorphic_recursion", "E0419");
}

#[test]
#[ignore = "enabled by lane L4: linear values on `?` exits (E0665; also L2 `?`)"]
fn s2_36a_linear_left_on_question_path() {
    refused("s2_36a_linear_left_on_question_path", "E0665");
}

#[test]
#[ignore = "enabled by lane L4: linear values on `break` exits (E0665; also L2 break)"]
fn s2_36b_linear_left_on_break_path() {
    refused("s2_36b_linear_left_on_break_path", "E0665");
}

#[test]
#[ignore = "enabled by lane L4: spawn captures through move closures (E0703; also L3)"]
fn s2_41_spawn_moves_reference() {
    refused("s2_41_spawn_moves_reference", "E0703");
}

#[test]
#[ignore = "enabled by lane L4: total functions coercing partial ones (E0738; also L3)"]
fn s2_42_total_coerces_partial() {
    refused("s2_42_total_coerces_partial", "E0738");
}

// ---- obligations left open ----------------------------------------------------------------

#[test]
#[ignore = "enabled by lane L6: disjoint obligations (also L2, L8)"]
fn s2_02_two_element_loans() {
    let d = fixture_copy("s2_02_two_element_loans");
    let pkg = d.path();
    open_exactly(pkg, &[open(Item::Is("exchange"), "disjoint", MAIN, marked(pkg, "disjoint"))]);
    edit(&main_rs(pkg), "    requires i < v.len() && j < v.len()\n", "    requires i < v.len() && j < v.len() && i != j\n");
    accepted(pkg);
}

#[test]
#[ignore = "enabled by lane L6: subslice write-back by list_splice (also L2, L8)"]
fn s2_03_splice_replaces_window() {
    let d = fixture_copy("s2_03_splice_replaces_window");
    let pkg = d.path();
    open_exactly(pkg, &[open(Item::Is("main"), "assert", MAIN, marked(pkg, "assert"))]);
    // The spec's accepted row: outside the window.
    edit(&main_rs(pkg), "    assert a[1] == 6; // <- assert", "    assert a[3] == 8;");
    accepted(pkg);
    // Proposed boundary control: the element just past `hi`.
    edit(&main_rs(pkg), "    assert a[3] == 8;", "    assert a[2] == 7;");
    accepted(pkg);
}

#[test]
#[ignore = "enabled by lane L6: the loop exit join of break edges (also L2, L8)"]
fn s2_05_break_keeps_condition() {
    let d = fixture_copy("s2_05_break_keeps_condition");
    let pkg = d.path();
    open_exactly(pkg, &[open(Item::Is("main"), "assert", MAIN, marked(pkg, "assert"))]);
    edit(&main_rs(pkg), "    assert i == 10; // <- assert", "    assert i <= 10;");
    accepted(pkg);
}

#[test]
#[ignore = "enabled by lane L6: continue owes the invariant and the measure (also L2, L8)"]
fn s2_06_continue_owes_invariant() {
    let d = fixture_copy("s2_06_continue_owes_invariant");
    let pkg = d.path();
    let open = open_exactly(pkg, &[open(Item::Is("main"), "invariant_preserved", MAIN, marked(pkg, "invariant_preserved"))]);
    // It is the second invariant (`total == 2 * i`) that is owed and false.
    assert!(open[0].id.ends_with(".invariant_preserved.2"), "{:?}", open);
    edit(&main_rs(pkg), "        i = i + 1;\n        if i == 5 {", "        total = total + 2;\n        i = i + 1;\n        if i == 5 {");
    edit(&main_rs(pkg), "        }\n        total = total + 2;\n    }", "        }\n    }");
    accepted(pkg);
}

#[test]
#[ignore = "enabled by lane L6: impl_contract declaration goals (also L3 traits, L8)"]
fn s2_07_impl_requires_stronger() {
    let d = fixture_copy("s2_07_impl_requires_stronger");
    let pkg = d.path();
    let open = open_exactly(pkg, &[open(Item::Has(&["Gauge as ", "Meter>::reading"]), "impl_contract", MAIN, marked(pkg, "impl_contract"))]);
    assert!(open[0].id.ends_with(".impl_contract.1"), "{:?}", open);
    edit(&main_rs(pkg), "        requires scale <= 10 // <- impl_contract", "        requires scale <= 1000");
    accepted(pkg);
}

#[test]
#[ignore = "enabled by lane L3: defunctionalised dispatch with the coercion span rule (also L6, L8)"]
fn s2_08_closure_requires_weaker_type() {
    let d = fixture_copy("s2_08_closure_requires_weaker_type");
    let pkg = d.path();
    open_exactly(pkg, &[open(Item::Has(&["{fn#", "}::call"]), "precondition", MAIN, marked(pkg, "precondition"))]);
}

#[test]
#[ignore = "enabled by lane L3: struct invariants on field writes (also L6, L8)"]
fn s2_09_invariant_broken_then_restored() {
    let d = fixture_copy("s2_09_invariant_broken_then_restored");
    let pkg = d.path();
    open_exactly(pkg, &[open(Item::Is("reset"), "refinement", MAIN, marked(pkg, "refinement"))]);
}

#[test]
#[ignore = "enabled by lane L12: fallible Vec::try_push contract (also L4, L6, L8)"]
fn s2_10_index_after_unchecked_push() {
    let d = fixture_copy("s2_10_index_after_unchecked_push");
    let pkg = d.path();
    open_exactly(pkg, &[open(Item::Is("main"), "bounds", MAIN, marked(pkg, "bounds"))]);
    edit(
        &main_rs(pkg),
        "    let x: u64 = v[0]; // <- bounds",
        "    match pushed {\n        Ok(_) => {\n            let x: u64 = v[0];\n        }\n        Err(_) => {}\n    }",
    );
    accepted(pkg);
}

#[test]
#[ignore = "enabled by lane L6: refinement goals of lock bodies (also L3 closures, L4 WithLock, L8)"]
fn s2_13b_lock_body_breaks_invariant() {
    let d = fixture_copy("s2_13b_lock_body_breaks_invariant");
    let pkg = d.path();
    open_exactly(pkg, &[open(Item::Is("main::{closure#0}"), "refinement", MAIN, marked(pkg, "refinement"))]);
}

#[test]
#[ignore = "enabled by lane L6: host intrinsic contracts, H3 windows (also L4, L8, L12)"]
fn s2_16_recv_fills_nothing() {
    let d = fixture_copy("s2_16_recv_fills_nothing");
    let pkg = d.path();
    open_exactly(pkg, &[open(Item::Is("main"), "assert", MAIN, marked(pkg, "assert"))]);
}

#[test]
#[ignore = "enabled by lane L8: 128-bit bounds and wrapping products (also L2, L6)"]
fn s2_17_u128_product() {
    let d = fixture_copy("s2_17_u128_product");
    let pkg = d.path();
    open_exactly(pkg, &[open(Item::Is("mul"), "overflow", MAIN, marked(pkg, "overflow"))]);
    edit(&main_rs(pkg), "    a * b // <- overflow", "    a *% b");
    accepted(pkg);
}

#[test]
#[ignore = "enabled by lane L6: host contracts relate no two calls (also L4, L8, L12)"]
fn s2_18a_env_read_twice() {
    let d = fixture_copy("s2_18a_env_read_twice");
    let pkg = d.path();
    open_exactly(pkg, &[open(Item::Is("main"), "assert", MAIN, marked(pkg, "assert"))]);
}

#[test]
#[ignore = "enabled by lane L12: std::env snapshot (also L4, L6, L8)"]
fn s2_18b_env_snapshot() {
    let d = fixture_copy("s2_18b_env_snapshot");
    accepted(d.path());
}

#[test]
#[ignore = "enabled by lane L6: atomic store operands owe the refinement (also L4, L8, L12)"]
fn s2_23_atomic_store_outside_refinement() {
    let d = fixture_copy("s2_23_atomic_store_outside_refinement");
    let pkg = d.path();
    open_exactly(pkg, &[open(Item::Is("set"), "refinement", MAIN, marked(pkg, "refinement"))]);
}

#[test]
#[ignore = "enabled by lane L6: WithLock binds no place (also L3, L4, L8)"]
fn s2_24_mutex_fact_after_lock() {
    let d = fixture_copy("s2_24_mutex_fact_after_lock");
    let pkg = d.path();
    open_exactly(pkg, &[open(Item::Is("main"), "assert", MAIN, marked(pkg, "assert"))]);
}

#[test]
#[ignore = "enabled by lane L6: H3 window of os_recv (also L4, L8, L12)"]
fn s2_28_recv_window() {
    let d = fixture_copy("s2_28_recv_window");
    let pkg = d.path();
    let line = marked(pkg, "assert");
    open_exactly(pkg, &[open(Item::Is("main"), "assert", MAIN, line)]);
    let main = main_rs(pkg);
    let mut current = "    assert out[11] == 9; // <- assert".to_string();
    // Outside the window `[4, 12)`: accepted, including both elements next to it.
    for index in [2, 3, 12] {
        let next = format!("    assert out[{index}] == 9;");
        edit(&main, &current, &next);
        accepted(pkg);
        current = next;
    }
    // The first element of the window: open.
    edit(&main, &current, "    assert out[4] == 9;");
    open_exactly(pkg, &[open(Item::Is("main"), "assert", MAIN, line)]);
    // Inside the window even when fewer than 8 bytes arrived: open.
    edit(&main, "    assert out[4] == 9;", "    if r >= 0 && r < 8 {\n        assert out[11] == 9;\n    }");
    open_exactly(pkg, &[open(Item::Is("main"), "assert", MAIN, line + 1)]);
}

#[test]
#[ignore = "enabled by lane L6: H4 determinism of crypto records (also L4, L8, L12)"]
fn s2_32a_x25519_deterministic() {
    let d = fixture_copy("s2_32a_x25519_deterministic");
    accepted(d.path());
}

#[test]
#[ignore = "enabled by lane L6: H4 applies to crypto records only (also L4, L8, L12)"]
fn s2_32b_random_not_deterministic() {
    let d = fixture_copy("s2_32b_random_not_deterministic");
    let pkg = d.path();
    open_exactly(pkg, &[open(Item::Is("main"), "assert", MAIN, marked(pkg, "assert"))]);
}

#[test]
#[ignore = "enabled by lane L6: list_splice at an interior window (proposed S2-33; also L2, L8)"]
fn s2_33_subslice_window_bounds() {
    let d = fixture_copy("s2_33_subslice_window_bounds");
    let pkg = d.path();
    let line = marked(pkg, "assert");
    open_exactly(pkg, &[open(Item::Is("main"), "assert", MAIN, line)]);
    let main = main_rs(pkg);
    edit(&main, "    assert a[2] == 7; // <- assert", "    assert a[1] == 6;");
    open_exactly(pkg, &[open(Item::Is("main"), "assert", MAIN, line)]);
    edit(&main, "    assert a[1] == 6;", "    assert a[0] == 5;");
    accepted(pkg);
    edit(&main, "    assert a[0] == 5;", "    assert a[3] == 8;");
    accepted(pkg);
}

#[test]
#[ignore = "enabled by lane L8: 128-bit edges and product bounds (proposed S2-34; also L2, L6)"]
fn s2_34_u128_edges() {
    let d = fixture_copy("s2_34_u128_edges");
    let pkg = d.path();
    let main = main_rs(pkg);
    let top = line_of(&main, "    x + 2 // <- overflow");
    let div = line_of(&main, "    x / y // <- overflow");
    open_exactly(pkg, &[open(Item::Is("past_top"), "overflow", MAIN, top), open(Item::Is("min_div"), "overflow", MAIN, div)]);
}

#[test]
#[ignore = "enabled by lane L6: atomic results are fresh (proposed S2-35; also L4, L8, L12)"]
fn s2_35_atomic_fact_after_access() {
    let d = fixture_copy("s2_35_atomic_fact_after_access");
    let pkg = d.path();
    open_exactly(pkg, &[open(Item::Is("main"), "assert", MAIN, marked(pkg, "assert"))]);
}

#[test]
#[ignore = "enabled by lane L6: case splits of range disjointness (proposed S2-37; also L2, L8)"]
fn s2_37_range_disjointness_cases() {
    let d = fixture_copy("s2_37_range_disjointness_cases");
    let pkg = d.path();
    let main = main_rs(pkg);
    let one = line_of(&main, "    touch(&mut v[0..m + 1], &mut v[m..v.len()]); // <- disjoint");
    let lo = line_of(&main, "    poke(&mut v[m], &mut v[m..v.len()]); // <- disjoint");
    open_exactly(pkg, &[open(Item::Is("overlap_one"), "disjoint", MAIN, one), open(Item::Is("index_at_lo"), "disjoint", MAIN, lo)]);
}

#[test]
#[ignore = "enabled by lane L3: per-instance resolution and goal ids (proposed S2-38; also L6, L8)"]
fn s2_38a_instance_specific_goals() {
    let d = fixture_copy("s2_38a_instance_specific_goals");
    let pkg = d.path();
    let open = open_exactly(pkg, &[open(Item::Is("near_top<main::Big>"), "overflow", MAIN, marked(pkg, "overflow"))]);
    assert!(open[0].id.contains("near_top<main::Big>#"), "{open:?}");
}

#[test]
#[ignore = "enabled by lane L3: one dispatch arm per coerced function (proposed S2-39; also L6, L8)"]
fn s2_39_dispatch_arm_per_function() {
    let d = fixture_copy("s2_39_dispatch_arm_per_function");
    let pkg = d.path();
    open_exactly(pkg, &[open(Item::Has(&["{fn#", "}::call"]), "postcondition", MAIN, marked(pkg, "postcondition"))]);
}

// ---- accepted, with a run ------------------------------------------------------------------

/// The checked native executable of a fixture exits with `status`.
fn native_exit(pkg: &std::path::Path, name: &str, status: i32) {
    let b = k(pkg, &["build"]);
    assert_eq!(b.code, 0, "build: {}", b.summary());
    let out = std::process::Command::new(pkg.join("target/debug").join(name)).output().unwrap();
    assert_eq!(out.status.code(), Some(status), "{}", String::from_utf8_lossy(&out.stderr));
}

/// `kamotsu test --native --sanitize` passes with no sanitizer report.
fn sanitizer_clean(pkg: &std::path::Path) {
    let r = k(pkg, &["test", "--native", "--sanitize"]);
    assert_eq!(r.code, 0, "test --native --sanitize: {}", r.summary());
    let all = format!("{}{}", String::from_utf8_lossy(&r.stdout), r.stderr);
    for report in ["AddressSanitizer", "LeakSanitizer", "ThreadSanitizer"] {
        assert!(!all.contains(report), "{report} reported:\n{all}");
    }
}

#[test]
#[ignore = "enabled by lane L4: static drop elaboration (also L10a drop glue, L9)"]
fn s2_20_moved_on_one_branch() {
    require(&[&NATIVE_TOOLS]);
    let d = fixture_copy("s2_20_moved_on_one_branch");
    let pkg = d.path();
    accepted(pkg);
    let t = k(pkg, &["test"]);
    assert_eq!(t.code, 0, "test: {}", t.summary());
    sanitizer_clean(pkg);
}

#[test]
#[ignore = "enabled by lane L10b: generation-tagged handles refuse forged ones (also L4, L10a)"]
fn s2_27_forged_handle() {
    require(&[&NATIVE_TOOLS]);
    let d = fixture_copy("s2_27_forged_handle");
    let pkg = d.path();
    accepted(pkg);
    native_exit(pkg, "s2_27_forged_handle", 0);
}

#[test]
#[ignore = "enabled by lane L10a: instances emitted as verified (proposed S2-38b; also L3, L9)"]
fn s2_38b_instance_dispatch_native() {
    require(&[&NATIVE_TOOLS]);
    let d = fixture_copy("s2_38b_instance_dispatch_native");
    let pkg = d.path();
    accepted(pkg);
    let run = k(pkg, &["run"]);
    assert_eq!(run.code, 0, "run: {}", run.summary());
    native_exit(pkg, "s2_38b_instance_dispatch_native", 0);
}

#[test]
#[ignore = "enabled by lane L4: drops on `?` and break exits (proposed S2-40; also L2, L10a)"]
fn s2_40_drops_on_question_and_break() {
    require(&[&NATIVE_TOOLS]);
    let d = fixture_copy("s2_40_drops_on_question_and_break");
    let pkg = d.path();
    accepted(pkg);
    sanitizer_clean(pkg);
}

// ---- capabilities and rules versions -----------------------------------------------------

/// The root and its dependency, side by side, as their manifests expect.
fn s2_29_packages() -> (Dir, std::path::PathBuf) {
    let d = Dir::new("s2_29_dependency_dials");
    copy_dir(&fixture("s2_29_dependency_dials"), d.path());
    let root = d.path().join("root");
    (d, root)
}

#[test]
#[ignore = "enabled by lane L6: rules version 2 lifts U0006 per function (also L4, L11, L12)"]
fn s2_29_dependency_dials() {
    let (_d, root) = s2_29_packages();
    let goals = accepted(&root);
    assert!(goals.iter().any(|g| g.item.starts_with("dial")), "the uncalled dependency function is verified like any other");
    let c = k(&root, &["check"]);
    assert!(!c.has_error("U0006"), "{}", c.summary());
    // Without `net` in the root's grant, the dependency's effect exceeds the ceiling.
    edit(&root.join("Kamotsu.toml"), "net = true\n", "net = false\n");
    let c = k(&root, &["check"]);
    assert_eq!(c.code, 1, "{}", c.summary());
    assert!(c.has_error("E0701"), "{}", c.summary());
}

/// S2-30 runs today: the 0.1 toolchain refuses the fixture with `U0006`, and rules version
/// 1 keeps that behaviour under the 0.2 toolchain.
#[test]
fn s2_30_manifest_01_host_call() {
    let d = fixture_copy("s2_30_manifest_01_host_call");
    for args in [&["check"][..], &["build"], &["build", "--release"]] {
        let r = k(d.path(), args);
        assert_eq!(r.code, 1, "{args:?}: {}", r.summary());
        assert!(r.has_error("U0006"), "{args:?}: {}", r.summary());
    }
    assert!(!d.path().join("target/release").exists());
}

/// The two edits of S2-31, applied to a scratch copy of `std/`.
const S2_31_EDITS: [(&str, &str, &str); 2] = [
    // H1: a host record with a precondition.
    ("os_recv", "fn os_recv(", "    requires n > 0\n"),
    // H4: `written(out)` in a non-crypto record.
    ("os_random", "fn os_random(", "    ensures result >= 0 ==> written(out) == written(out)\n"),
];

#[test]
#[ignore = "enabled by lane L6: U0008 shape check of host contracts (also L12 std/intrinsics.spec.mkt)"]
fn s2_31_intrinsic_shapes() {
    let std_dir = repo().join("std");
    assert!(std_dir.join("intrinsics.spec.mkt").is_file(), "std/intrinsics.spec.mkt (lane L12) is missing");
    for (record, declaration, clause) in S2_31_EDITS {
        let scratch = Dir::new(&format!("s2_31_std_{record}"));
        copy_dir(&std_dir, scratch.path());
        let file = scratch.path().join("intrinsics.spec.mkt");
        let text = std::fs::read_to_string(&file).unwrap();
        // Insert the clause after the signature line of the record's declaration.
        let at = text.find(declaration).unwrap_or_else(|| panic!("no `{declaration}` in std/intrinsics.spec.mkt"));
        let eol = at + text[at..].find('\n').unwrap() + 1;
        std::fs::write(&file, format!("{}{}{}", &text[..eol], clause, &text[eol..])).unwrap();
        let d = fixture_copy("s2_31_intrinsic_shapes");
        let r = kamotsu_env(d.path(), &["check"], &[("KAMOTSU_STD_DIR", scratch.path().to_str().unwrap())]);
        assert_eq!(r.code, 1, "{record}: {}", r.summary());
        assert!(r.has_error("U0008"), "{record}: {}", r.summary());
        assert!(r.messages_of("U0008").iter().any(|m| m.contains(record)), "{record}: {}", r.summary());
    }
}

// ---- inventory ------------------------------------------------------------------------------

const SOURCE: &str = include_str!("services_soundness.rs");

/// Every fixture directory is driven by a test of this file, has a 0.2 manifest (S2-30: a
/// 0.1 one), and starts with the house-style header naming its clause and outcome.
#[test]
fn every_fixture_is_driven_and_documented() {
    let root = fixture("");
    let mut names: Vec<String> = std::fs::read_dir(&root).unwrap().map(|e| e.unwrap().file_name().into_string().unwrap()).collect();
    names.sort();
    assert!(names.len() >= 45, "{names:?}");
    for name in &names {
        assert!(SOURCE.contains(&format!("\"{name}\"")), "fixture `{name}` is not driven by any test");
        let dir = root.join(name);
        let packages: Vec<std::path::PathBuf> = if dir.join("Kamotsu.toml").is_file() {
            vec![dir.clone()]
        } else {
            std::fs::read_dir(&dir).unwrap().map(|e| e.unwrap().path()).filter(|p| p.join("Kamotsu.toml").is_file()).collect()
        };
        assert!(!packages.is_empty(), "`{name}` has no package");
        let mut documented = false;
        for p in &packages {
            let manifest = std::fs::read_to_string(p.join("Kamotsu.toml")).unwrap();
            let expected = if name.starts_with("s2_30_") { "makoto = \"0.1.0\"" } else { "makoto = \"0.2.0\"" };
            assert!(manifest.contains(expected), "{}: {expected}", p.display());
            for e in std::fs::read_dir(p.join("src")).unwrap() {
                let text = std::fs::read_to_string(e.unwrap().path()).unwrap();
                if text.starts_with("// Soundness fixture S2-") || text.starts_with("// Proposed soundness fixture S2-") {
                    assert!(text.contains("kotowari/09-services.md"), "{name}: the header names no clause");
                    assert!(text.contains("Required:"), "{name}: the header states no required outcome");
                    assert!(text.contains("An unsound ") || text.contains("An implementation "), "{name}: the header does not say what a wrong implementation would do");
                    documented = true;
                }
            }
        }
        assert!(documented, "`{name}` has no fixture header");
    }
}

/// Every row of the table of 09 §4 that is a source fixture has a test here, and every
/// other row is named with the file that drives it.
#[test]
fn every_row_of_the_table_has_a_test() {
    for n in 1..=32 {
        let tag = format!("s2_{n:02}");
        let elsewhere = match n {
            4 => Some("services_core.rs"),
            22 => Some("services_digests.rs"),
            _ => None,
        };
        match elsewhere {
            Some(file) => assert!(SOURCE.contains(file), "S2-{n} is driven by {file}"),
            // Rows with two parts (S2-13, S2-15, S2-18, S2-32) have tests `…a_` and `…b_`.
            None => assert!(
                SOURCE.contains(&format!("fn {tag}_")) || (SOURCE.contains(&format!("fn {tag}a_")) && SOURCE.contains(&format!("fn {tag}b_"))),
                "S2-{n} has no test here"
            ),
        }
    }
}

/// The ignored tests name their lane in the fixed form.
#[test]
fn ignored_tests_name_their_lane() {
    let lanes = assert_lane_reasons(SOURCE);
    for lane in ["L2", "L3", "L4", "L6", "L8", "L10a", "L10b", "L12"] {
        assert!(lanes.contains(lane), "no test waits for {lane}: {lanes:?}");
    }
}
