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
//! Opt-in rows run the native toolchain or sanitizers and declare their prerequisites.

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
fn s2_01_match_moves_borrowed_payload() {
    refused("s2_01_match_moves_borrowed_payload", "E0661");
}

#[test]
fn s2_11_box_used_after_move() {
    refused("s2_11_box_used_after_move", "E0650");
}

#[test]
fn s2_12_vec_and_element_loan() {
    refused("s2_12_vec_and_element_loan", "E0660");
}

#[test]
fn s2_13a_lock_body_uses_net() {
    refused("s2_13a_lock_body_uses_net", "E0702");
}

#[test]
fn s2_14_spawn_captures_borrow() {
    refused("s2_14_spawn_captures_borrow", "E0703");
}

#[test]
fn s2_15a_total_calls_partial() {
    refused("s2_15a_total_calls_partial", "E0738");
}

#[test]
fn s2_15b_loop_without_decreases() {
    refused("s2_15b_loop_without_decreases", "E0737");
}

#[test]
fn s2_19_cycle_through_fn_value() {
    refused("s2_19_cycle_through_fn_value", "E0740");
}

#[test]
fn s2_21_write_through_shared() {
    refused("s2_21_write_through_shared", "E0662");
}

#[test]
fn s2_25_stream_dropped_on_error_path() {
    refused("s2_25_stream_dropped_on_error_path", "E0665");
}

#[test]
fn s2_26_polymorphic_recursion() {
    refused("s2_26_polymorphic_recursion", "E0419");
}

#[test]
fn s2_36a_linear_left_on_question_path() {
    refused("s2_36a_linear_left_on_question_path", "E0665");
}

#[test]
fn s2_36b_linear_left_on_break_path() {
    refused("s2_36b_linear_left_on_break_path", "E0665");
}

#[test]
fn s2_41_spawn_moves_reference() {
    refused("s2_41_spawn_moves_reference", "E0703");
}

#[test]
fn s2_42_total_coerces_partial() {
    refused("s2_42_total_coerces_partial", "E0738");
}

// ---- obligations left open ----------------------------------------------------------------

#[test]
fn s2_02_two_element_loans() {
    let d = fixture_copy("s2_02_two_element_loans");
    let pkg = d.path();
    open_exactly(pkg, &[open(Item::Is("exchange"), "disjoint", MAIN, marked(pkg, "disjoint"))]);
    edit(&main_rs(pkg), "    requires i < v.len() && j < v.len()\n", "    requires i < v.len() && j < v.len() && i != j\n");
    accepted(pkg);
}

#[test]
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
fn s2_05_break_keeps_condition() {
    let d = fixture_copy("s2_05_break_keeps_condition");
    let pkg = d.path();
    open_exactly(pkg, &[open(Item::Is("main"), "assert", MAIN, marked(pkg, "assert"))]);
    edit(&main_rs(pkg), "    assert i == 10; // <- assert", "    assert i <= 10;");
    accepted(pkg);
}

#[test]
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
fn s2_07_impl_requires_stronger() {
    let d = fixture_copy("s2_07_impl_requires_stronger");
    let pkg = d.path();
    let open = open_exactly(pkg, &[open(Item::Has(&["Gauge as ", "Meter>::reading"]), "impl_contract", MAIN, marked(pkg, "impl_contract"))]);
    assert!(open[0].id.ends_with(".impl_contract.1"), "{:?}", open);
    edit(&main_rs(pkg), "        requires scale <= 10 // <- impl_contract", "        requires scale <= 1000");
    accepted(pkg);
}

#[test]
fn s2_08_closure_requires_weaker_type() {
    let d = fixture_copy("s2_08_closure_requires_weaker_type");
    let pkg = d.path();
    open_exactly(pkg, &[open(Item::Has(&["{fn#", "}::call"]), "precondition", MAIN, marked(pkg, "precondition"))]);
}

#[test]
fn s2_09_invariant_broken_then_restored() {
    let d = fixture_copy("s2_09_invariant_broken_then_restored");
    let pkg = d.path();
    open_exactly(pkg, &[open(Item::Is("reset"), "refinement", MAIN, marked(pkg, "refinement"))]);
}

/// The call domain is owed over the entire base type. A failure at a write
/// must be detected even when the caller supplies a valid initial counter.
#[test]
fn called_and_bounded_struct_invariant_is_checked_at_each_site() {
    const SOURCE: &str = r#"
spec fn digit(n: u8) -> bool requires n <= 255 { n < 10 }
struct Counter { n: u8 } invariant |c| digit(c.n) && forall |i in 0..c.n| i < 9
fn reset(c: &mut Counter) { c.n = 9; }
fn main() {
    let mut c = Counter { n: 1 };
    reset(&mut c);
}
"#;
    let package = |source: &str| {
        let dir = fixture_copy("s2_09_invariant_broken_then_restored");
        // Keep the release check usable on hosts without the native linker.
        let manifest = dir.path().join("Kamotsu.toml");
        let settings = std::fs::read_to_string(&manifest).unwrap();
        std::fs::write(manifest, format!("{settings}\n[library]\nmodules = [\"counter\"]\n")).unwrap();
        std::fs::rename(main_rs(dir.path()), dir.path().join("src/counter.mkt")).unwrap();
        std::fs::write(dir.path().join("src/counter.mkt"), source).unwrap();
        dir
    };
    let good = package(SOURCE);
    let proved = accepted(good.path());
    assert_eq!(proved.len(), 7, "{proved:?}");
    let policy = write_policy(good.path(), &[], None);
    released_and_verified(good.path(), "s2_09_invariant_broken_then_restored", policy);
    for (from, to, expected) in [
        ("n <= 255", "n < 255", "counter::Counter#d.spec_wf.1"),
        ("c.n = 9", "c.n = 10", "counter::reset#s0.refinement.1"),
        ("i < 9", "i < 8", "counter::reset#s0.refinement.1"),
        ("n: 1 }", "n: 12 }", "counter::main#s1.refinement.1"),
    ] {
        let d = package(&SOURCE.replace(from, to));
        let run = kamotsu_without_lean(d.path(), &["prove"]);
        assert_eq!(run.code, 1, "{}", run.summary());
        let all = goals(&run);
        assert_eq!(all.len(), 7, "{all:?}");
        let open: Vec<_> = all.iter().filter(|g| g.status != "proved").collect();
        assert_eq!(open.len(), 1, "{from}: {all:?}");
        assert_eq!(open[0].status, "open");
        assert_eq!(open[0].id, expected);
        let release = kamotsu_without_lean(d.path(), &["build", "--release", "--unreviewed"]);
        assert!(release.code == 1 && release.has_error("K0301"), "{}", release.summary());
        assert!(!d.path().join("target/release").exists());
    }
}

#[test]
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
fn s2_13b_lock_body_breaks_invariant() {
    let d = fixture_copy("s2_13b_lock_body_breaks_invariant");
    let pkg = d.path();
    open_exactly(pkg, &[open(Item::Is("main::{closure#0}"), "refinement", MAIN, marked(pkg, "refinement"))]);
}

#[test]
fn s2_16_recv_fills_nothing() {
    let d = fixture_copy("s2_16_recv_fills_nothing");
    let pkg = d.path();
    open_exactly(pkg, &[open(Item::Is("main"), "assert", MAIN, marked(pkg, "assert"))]);
}

#[test]
fn s2_17_u128_product() {
    let d = fixture_copy("s2_17_u128_product");
    let pkg = d.path();
    open_exactly(pkg, &[open(Item::Is("mul"), "overflow", MAIN, marked(pkg, "overflow"))]);
    edit(&main_rs(pkg), "    a * b // <- overflow", "    a *% b");
    accepted(pkg);
}

#[test]
fn s2_18a_env_read_twice() {
    let d = fixture_copy("s2_18a_env_read_twice");
    let pkg = d.path();
    open_exactly(pkg, &[open(Item::Is("main"), "assert", MAIN, marked(pkg, "assert"))]);
}

#[test]
fn s2_18b_env_snapshot() {
    let d = fixture_copy("s2_18b_env_snapshot");
    let pkg = d.path();
    accepted(pkg);
    let main = main_rs(pkg);
    // Lookup returns the full length even when only the prefix fits.
    edit(&main, "let mut b: [u8; 16] = [0u8; 16];", "let mut b: [u8; 1] = [0u8; 1];");
    accepted(pkg);
    edit(&main, "s.get(b\"HOME\", &mut b)", "s.get(b\"PATH\", &mut b)");
    open_exactly(pkg, &[open_anywhere(Item::Is("main"), "assert")]);
}

#[test]
fn snapshot_lookup_needs_the_same_image_and_only_relates_status() {
    let d = fixture_copy("s2_18b_env_snapshot");
    let pkg = d.path();
    let main = main_rs(pkg);
    edit(&main, "assert n1 == n2;", "assert a == b;");
    open_exactly(pkg, &[open_anywhere(Item::Is("main"), "assert")]);
    edit(&main, "assert a == b;", r#"
            match env::snapshot() {
                Ok(other) => {
                    let n3: i64 = other.get(b"HOME", &mut b);
                    assert n1 == n3;
                }
                Err(_) => {}
            }"#);
    open_exactly(pkg, &[open_anywhere(Item::Is("main"), "assert")]);
}

#[test]
fn snapshot_get_truncates_and_reports_allocation_failure() {
    use makoto_interp::{AllocFailure, Interpreter, RunOptions, World};
    let d = fixture_copy("s2_18b_env_snapshot");
    let pkg = d.path();
    edit(&pkg.join("Kamotsu.toml"), "env = true", "env = true\nio = true");
    std::fs::write(main_rs(pkg), r#"
use std::env;
fn main() uses alloc, env, io {
    match env::snapshot() {
        Ok(s) => {
            let mut out: [u8; 2] = [9u8; 2];
            let n: i64 = s.get(b"COLOR", &mut out);
            print_int(n);
            let missing: i64 = s.get(b"ABSENT", &mut out);
            print_int(missing);
            let invalid: i64 = s.get(b"", &mut out);
            print_int(invalid);
            print_bytes(&out);
        }
        Err(_) => { print_str("allocation error"); }
    }
}"#).unwrap();
    let p = kamotsu::load(pkg).unwrap();
    let world = World::from_json(r#"{"env":{"COLOR":"amber","C":"other"}}"#).unwrap();
    for (alloc_failure, expected) in [(AllocFailure::Never, "5-2-22am"), (AllocFailure::At(0), "allocation error")] {
        let options = RunOptions { world: world.clone(), alloc_failure, ..RunOptions::default() };
        let mut output = Vec::new();
        let r = Interpreter::new(p.program()).unwrap().with_run_options(options).run_entry(&mut output).unwrap();
        assert_eq!(r.exit_status, Some(0), "{:?}", r.run);
        assert!(r.run.violations.is_empty() && r.run.unknown.is_empty(), "{:?}", r.run);
        assert_eq!(output, expected.as_bytes());
    }
}

#[test]
fn s2_23_atomic_store_outside_refinement() {
    let d = fixture_copy("s2_23_atomic_store_outside_refinement");
    let pkg = d.path();
    open_exactly(pkg, &[open(Item::Is("set"), "refinement", MAIN, marked(pkg, "refinement"))]);
}

#[test]
fn s2_24_mutex_fact_after_lock() {
    let d = fixture_copy("s2_24_mutex_fact_after_lock");
    let pkg = d.path();
    open_exactly(pkg, &[open(Item::Is("main"), "assert", MAIN, marked(pkg, "assert"))]);
}

#[test]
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
fn s2_32a_x25519_deterministic() {
    let d = fixture_copy("s2_32a_x25519_deterministic");
    let pkg = d.path();
    let main = main_rs(pkg);
    let line = line_of(&main, "assert a == b;");
    let proved = accepted(pkg);
    assert!(proved.iter().any(|g| g.class == "assert" && g.line == line));

    // H4 overwrites the complete window independently of its old contents.
    edit(&main, "let mut b: [u8; 32] = [0u8; 32]", "let mut b: [u8; 32] = [9u8; 32]");
    accepted(pkg);

    // The private Core projection carries the input tuple. Its body is
    // never an equation for the bytes written by the provider.
    edit(&main, "assert a == b;", "assert a == sk;");
    open_exactly(pkg, &[open(Item::Is("main"), "assert", MAIN, line)]);
    edit(&main, "assert a == sk;", "assert a == b;");
    edit(&main, "if r1 >= 0 && r2 >= 0", "if r1 >= 0");
    open_exactly(pkg, &[open(Item::Is("main"), "assert", MAIN, line)]);
}

#[test]
fn s2_32b_random_not_deterministic() {
    let d = fixture_copy("s2_32b_random_not_deterministic");
    let pkg = d.path();
    open_exactly(pkg, &[open(Item::Is("main"), "assert", MAIN, marked(pkg, "assert"))]);
}

#[test]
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
fn s2_34_u128_edges() {
    let d = fixture_copy("s2_34_u128_edges");
    let pkg = d.path();
    let main = main_rs(pkg);
    let top = line_of(&main, "    x + 2 // <- overflow");
    let div = line_of(&main, "    x / y // <- div_zero");
    open_exactly(pkg, &[open(Item::Is("past_top"), "overflow", MAIN, top), open(Item::Is("min_div"), "div_zero", MAIN, div)]);
}

#[test]
fn s2_35_atomic_fact_after_access() {
    let d = fixture_copy("s2_35_atomic_fact_after_access");
    let pkg = d.path();
    open_exactly(pkg, &[open(Item::Is("main"), "assert", MAIN, marked(pkg, "assert"))]);
}

#[test]
fn s2_37_range_disjointness_cases() {
    let d = fixture_copy("s2_37_range_disjointness_cases");
    let pkg = d.path();
    let main = main_rs(pkg);
    let one = line_of(&main, "    touch(&mut v[0..m + 1], &mut v[m..v.len()]); // <- disjoint");
    let lo = line_of(&main, "    poke(&mut v[m], &mut v[m..v.len()]); // <- disjoint");
    open_exactly(pkg, &[open(Item::Is("overlap_one"), "disjoint", MAIN, one), open(Item::Is("index_at_lo"), "disjoint", MAIN, lo)]);
}

#[test]
fn s2_38a_instance_specific_goals() {
    let d = fixture_copy("s2_38a_instance_specific_goals");
    let pkg = d.path();
    let open = open_exactly(pkg, &[open(Item::Is("near_top<main::Big>"), "overflow", MAIN, marked(pkg, "overflow"))]);
    assert!(open[0].id.contains("near_top<main::Big>#"), "{open:?}");
}

#[test]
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
#[ignore = "enabled by lane L10a: requires Xcode with AddressSanitizer and ThreadSanitizer"]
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
#[ignore = "enabled by lane L10a: requires the host native release tools"]
fn s2_27_forged_handle() {
    require(&[&NATIVE_RELEASE_TOOLS]);
    let d = fixture_copy("s2_27_forged_handle");
    let pkg = d.path();
    accepted(pkg);
    native_exit(pkg, "s2_27_forged_handle", 0);
}

#[test]
#[ignore = "enabled by lane L10a: requires the host native release tools"]
fn s2_38b_instance_dispatch_native() {
    require(&[&NATIVE_RELEASE_TOOLS]);
    let d = fixture_copy("s2_38b_instance_dispatch_native");
    let pkg = d.path();
    accepted(pkg);
    let run = k(pkg, &["run"]);
    assert_eq!(run.code, 0, "run: {}", run.summary());
    native_exit(pkg, "s2_38b_instance_dispatch_native", 0);
}

#[test]
#[ignore = "enabled by lane L10a: requires Xcode with AddressSanitizer and ThreadSanitizer"]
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
fn s2_29_dependency_dials() {
    let (_d, root) = s2_29_packages();
    let goals = accepted(&root);
    assert!(goals.iter().any(|g| g.item.starts_with("dial")), "the uncalled dependency function is verified like any other");
    let c = k(&root, &["check"]);
    assert!(!c.has_error("U0006"), "{}", c.summary());
    // Without `net` in the root's grant, the dependency's effect exceeds the ceiling.
    edit(&root.join("Kamotsu.toml"), "net = true", "net = false");
    let c = k(&root, &["check"]);
    assert_eq!(c.code, 1, "{}", c.summary());
    assert!(c.has_error("E0701"), "{}", c.summary());
}

/// S2-30 runs today: the 0.1 toolchain refuses the fixture with `U0006`, and rules version
/// 1 keeps that behaviour under the 0.2 toolchain.
#[test]
fn s2_30_manifest_01_host_call() {
    let d = fixture_copy("s2_30_manifest_01_host_call");
    for args in [&["check"][..], &["build"], &["build", "--release", "--unreviewed"]] {
        let r = k(d.path(), args);
        assert_eq!(r.code, 1, "{args:?}: {}", r.summary());
        assert!(r.has_error("U0006"), "{args:?}: {}", r.summary());
    }
    assert!(!d.path().join("target/release").exists());
}

/// S2-31. Check the records of the actual package after typing, at the
/// boundary where Ukehi must defend against any Core producer. The front
/// end's independent S2-31 test also applies both edits to the source text.
#[test]
fn s2_31_intrinsic_shapes() {
    use makoto_base::Span;
    use makoto_core::{Clause, ClauseOrigin, HostOp, IntTy, Intrinsic, Program, SpecFnId, Ty};
    use makoto_validate::build::*;

    fn refused(p: &Program, op: HostOp, rule: &str) {
        makoto_validate::validate(p).expect("the edited clause must remain well typed");
        let errors = ukehi::enumerate_with(p, ukehi::Rules::V2).err().expect("invalid host contract was admitted");
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert_eq!(errors[0].code, "U0008", "{errors:?}");
        assert!(errors[0].message.contains(op.name()) && errors[0].message.contains(rule), "{errors:?}");
    }

    let fixture = fixture_copy("s2_31_intrinsic_shapes");
    let pkg = kamotsu::load(fixture.path()).unwrap_or_else(|e| panic!("{:?}", e.diagnostics));
    let original = pkg.program();
    ukehi::enumerate_with(original, ukehi::Rules::V2).expect("the embedded contracts are admitted");
    let clause = |prop| Clause { prop, origin: ClauseOrigin::Intrinsic, span: Span::DUMMY };

    // H1. os_recv(h, out, start, n, deadline) may not require n > 0.
    let mut p = original.clone();
    let recv = p.fns.iter_mut().find(|f| f.intrinsic == Some(Intrinsic::Host(HostOp::Recv))).unwrap();
    let n = recv.params[3].local;
    let count = s_lift(s_local(n, recv.locals[n.index()].ty.clone()));
    recv.requires.push(clause(s_gt(count, s_int(0))));
    refused(&p, HostOp::Recv, "H1");

    // H4. Even a well-typed determinism clause for the exact written window
    // is inadmissible for os_random. Supply a typed spec function so the
    // crypto shape checker must reject the operation itself.
    let mut p = original.clone();
    let random = p.fns.iter_mut().find(|f| f.intrinsic == Some(Intrinsic::Host(HostOp::Random))).unwrap();
    let out = random.params[0].local;
    let n = random.params[1].local;
    let count = s_lift(s_local(n, random.locals[n.index()].ty.clone()));
    let buf = s_view(s_local(out, random.locals[out.index()].ty.clone()));
    let written = s_subrange(buf, s_int(0), count.clone());
    let fun = SpecFnId(p.spec_fns.len() as u32);
    let mut f = SpecFnBuilder::new("main", "stream", written.ty.clone());
    f.param("n", Ty::MathInt);
    p.spec_fns.push(f.finish(None, s_empty(Ty::Int(IntTy::U8))));
    let success = s_ge(s_lift(s_result(random.ret.clone())), s_int(0));
    let stream = s_call(fun, vec![count], written.ty.clone());
    random.ensures.push(clause(s_implies(success, s_eq(written, stream))));
    refused(&p, HostOp::Random, "H4");

    // A runtime directory must never select a different trusted declaration
    // table. Loading this altered file would invalidate both records.
    let scratch = Dir::new("s2_31_std");
    let mut changed = std::fs::read_to_string(repo().join("std/intrinsics.spec.mkt")).unwrap();
    for (name, addition) in [
        ("os_recv", "requires n > 0"),
        ("os_random", "ensures result >= 0 ==> written(out) == written(out)"),
    ] {
        let at = changed.find(&format!("pub fn {name}(")).unwrap();
        let end = at + changed[at..].find('\n').unwrap();
        changed.insert_str(end, &format!("\n    {addition}"));
    }
    std::fs::write(scratch.path().join("intrinsics.spec.mkt"), changed).unwrap();
    let r = kamotsu_env(fixture.path(), &["check"], &[("KAMOTSU_STD_DIR", scratch.path().to_str().unwrap())]);
    assert_eq!(r.code, 0, "a runtime override affected trusted contracts: {}", r.summary());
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
    assert_lane_reasons(SOURCE);
}

#[test]
fn trait_refinement_checks_the_promised_outcome_with_fresh_mutable_referents() {
    let d = fixture_copy("s2_07_impl_requires_stronger");
    let pkg = d.path();
    std::fs::write(main_rs(pkg), r#"
trait Set {
    fn set(&mut self, arg: u8) -> u8
        ensures result == old(self).level
        ensures self.level == arg; // <- impl_contract
}
struct Gauge { level: u8 }
impl Set for Gauge {
    fn set(&mut self, n: u8) -> u8
        ensures result == old(self).level
        ensures self.level <= n
    {
        let before = self.level;
        self.level = n;
        before
    }
}
fn main() {}
"#).unwrap();
    let open = open_exactly(pkg, &[open(Item::Has(&["Gauge as ", "Set>::set"]), "impl_contract", MAIN, marked(pkg, "impl_contract"))]);
    assert!(open[0].id.ends_with(".impl_contract.2"), "{open:?}");
    edit(&main_rs(pkg), "ensures self.level <= n", "ensures self.level == n");
    let goals = accepted(pkg);
    assert_eq!(goals.iter().filter(|g| g.class == "impl_contract").count(), 2);
}

#[test]
fn trait_law_cannot_be_weakened_by_restatement() {
    let d = fixture_copy("s2_07_impl_requires_stronger");
    let pkg = d.path();
    std::fs::write(main_rs(pkg), r#"
trait Ranked {
    spec fn le(x: Self, y: Self) -> bool;
    lemma reflexive(x: Self) ensures Self::le(x, x); // <- lemma
}
struct Key { rank: u8 }
impl Ranked for Key {
    spec fn le(a: Key, b: Key) -> bool { a.rank < b.rank }
    lemma reflexive(k: Key) ensures true {}
}
fn check<T: Ranked>(x: &T) {
    proof { T::reflexive(x); }
    assert T::le(x, x);
}
fn main() { let key = Key { rank: 2 }; check(&key); }
"#).unwrap();
    open_exactly(pkg, &[open(Item::Has(&["Key as ", "Ranked>::reflexive"]), "lemma", MAIN, marked(pkg, "lemma"))]);
    edit(&main_rs(pkg), "a.rank < b.rank", "a.rank <= b.rank");
    accepted(pkg);
    edit(&main_rs(pkg), "ensures true {}", "requires k.rank == 0 ensures true {}");
    open_exactly(pkg, &[open_anywhere(Item::Has(&["Key as ", "Ranked>::reflexive"]), "assert")]);
}
