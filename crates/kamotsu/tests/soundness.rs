//! The soundness regression fixtures of `kotowari/06-bootstrap.md` §4, end to end: one test per
//! row of the table, each driving the real, assembled `kamotsu` pipeline on a minimal package
//! under `tests/fixtures/soundness/<name>/` and asserting the stated outcome *and* its reason.
//!
//! Every row exists because a design review found a way an unsound toolchain could have
//! certified a wrong program. Unless a row is marked *accepted* its fixture MUST NOT verify,
//! and the point of refusal is part of what is asserted:
//!
//! * refused by the front end (type checker, Shimenawa, constant evaluation, control flow):
//!   `kamotsu check` fails with exactly the stated diagnostic code, and so does the release;
//! * an obligation left open: the front end accepts the source, the compiler refuses it,
//!   `kamotsu prove` leaves exactly the stated obligations open (ids and classes; everything
//!   else proved), and `kamotsu build --release` publishes nothing. The tests use Lean to
//!   refute false goals, relying only on the three admitted axioms;
//! * a definition rejected at admission: the compiler refuses the definition and the generated
//!   definitions fail trusted Lean elaboration (Saniwa `W0003`), for the stated reason;
//! * the assumption ledger: the compiler and release report the ledger before proving;
//! * Saniwa: hostile evidence presented to Saniwa's library API and to `kamotsu verify`;
//! * accepted: `check`, `prove`, `build --release` and `verify` succeed, with the stated property.
//!
//! A fixture the toolchain handles differently from the table is a finding: such a test is
//! marked `#[ignore = "<reason>"]` and recorded in `tests/fixtures/soundness/NOTES.md`.
//!
//! Groups, so that the suite can be run in pieces (proving is slow):
//! `front_end::` (no kernel needed, seconds), `ledger::` (no kernel needed),
//! `open::<fixture>`, `admission::<fixture>`, `evidence::`, `accepted::<fixture>` (each proves).
//! For example `cargo test -p kamotsu --test soundness front_end::`.
//!
//! Environment: `KAMOTSU_JOBS` (default 2 here; other engineers prove on the same host),
//! `KAMOTSU_KEEP_TEST_DIRS`. The proving tests need the pinned Lean, and those that release also
//! the native tools of the recipe: they are ignored by default and fail when they are asked to
//! run without them (`-- --include-ignored` runs everything). Every `kamotsu` invocation that
//! touches the kernel first authenticates the 2.5 GB Lean distribution by digest; the root
//! `Cargo.toml` builds `sha2` optimised even in the dev profile (`[profile.dev.package.sha2]`),
//! which makes that seconds rather than minutes per invocation.

mod common;

use common::*;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

// ---- packages and commands -------------------------------------------------------------

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/soundness").join(name)
}

/// A fresh copy of a fixture package (so that its lock, target directory and any rewrite stay
/// out of the source tree, and a stale lock can never count as the expected refusal).
fn package(name: &str) -> Dir {
    let d = Dir::new(name);
    copy_package(&fixture(name), d.path());
    assert!(d.path().join("Kamotsu.toml").is_file() && d.path().join("src/main.mkt").is_file(), "fixture `{name}` is incomplete");
    // This suite checks Saniwa's definition admission, scripts and proof-term format.
    edit(&d.path().join("Kamotsu.toml"), "[toolchain]", "[toolchain]\nproof_profile = \"saniwa/0.1\"");
    d
}

/// `kamotsu --message-format json <args>` in the package, with `KAMOTSU_JOBS` defaulting to 2.
fn k(pkg: &Path, args: &[&str]) -> Run {
    let jobs = std::env::var("KAMOTSU_JOBS").unwrap_or_else(|_| "2".to_string());
    kamotsu_env(pkg, args, &[("KAMOTSU_JOBS", jobs.as_str())])
}

fn check_passes(pkg: &Path) {
    let r = k(pkg, &["check"]);
    assert_eq!(r.code, 0, "check: {}", r.summary());
    assert!(r.errors().is_empty(), "check: {}", r.summary());
}

fn compiler_refuses_after_front_end(pkg: &Path, reason: &str) {
    kamotsu::load(pkg).unwrap_or_else(|e| panic!("front end: {:?}", e.diagnostics));
    let check = k(pkg, &["check"]);
    assert_eq!(check.code, 1, "{}", check.summary());
    assert!(check.has_error(reason) && check.has_error("K0208"), "{}", check.summary());
}

/// `(class, status)` of every obligation record of a `prove` run, by id.
fn obligation_records(r: &Run) -> BTreeMap<String, (String, String)> {
    r.messages
        .iter()
        .filter(|m| m["kind"] == "obligation")
        .map(|m| (m["id"].as_str().unwrap_or("").to_string(), (m["class"].as_str().unwrap_or("").to_string(), m["status"].as_str().unwrap_or("").to_string())))
        .collect()
}

/// `(id, class)` of every `K0201` (open obligation) diagnostic, parsed from its message
/// ``open obligation `<id>` (<class>): …``.
fn open_diagnostics(r: &Run) -> BTreeMap<String, String> {
    r.messages
        .iter()
        .filter(|m| m["kind"] == "diagnostic" && m["code"] == "K0201")
        .filter_map(|m| {
            let text = m["message"].as_str()?;
            let rest = text.strip_prefix("open obligation `")?;
            let (id, rest) = rest.split_once("` (")?;
            let (class, _) = rest.split_once(')')?;
            Some((id.to_string(), class.to_string()))
        })
        .collect()
}

fn expected(list: &[(&str, &str)]) -> BTreeMap<String, String> {
    list.iter().map(|(i, c)| (i.to_string(), c.to_string())).collect()
}

/// `kamotsu prove`: exactly `open` (id, class) are open, every other obligation of the package
/// is proved, and there are `total` obligations.
fn prove_leaves_open(pkg: &Path, open: &[(&str, &str)], total: usize) -> Run {
    let r = k(pkg, &["prove"]);
    let records = obligation_records(&r);
    assert_eq!(records.len(), total, "prove: obligation count\n{}", r.summary());
    let not_proved: BTreeMap<String, String> = records.iter().filter(|(_, (_, s))| s != "proved").map(|(i, (c, _))| (i.clone(), c.clone())).collect();
    assert_eq!(not_proved, expected(open), "prove: the open obligations\n{}", r.summary());
    for (id, (_, status)) in &records {
        if not_proved.contains_key(id) {
            assert_eq!(status, "open", "{id}: {}", r.summary());
        }
    }
    assert_eq!(open_diagnostics(&r), expected(open), "prove: K0201 diagnostics\n{}", r.summary());
    if open.is_empty() {
        assert_eq!(r.code, 0, "prove: {}", r.summary());
    } else {
        assert_eq!(r.code, 1, "prove: {}", r.summary());
    }
    r
}

/// `kamotsu build --release` publishes nothing; with `open`, it is refused because exactly
/// those obligations are open (`K0301`).
fn no_release(pkg: &Path, open: &[(&str, &str)]) -> Run {
    let r = k(pkg, &["build", "--release", "--unreviewed"]);
    assert_eq!(r.code, 1, "build --release: {}", r.summary());
    if !open.is_empty() {
        assert!(r.has_error("K0301"), "build --release: {}", r.summary());
        assert_eq!(open_diagnostics(&r), expected(open), "build --release: K0201 diagnostics\n{}", r.summary());
    }
    assert!(!pkg.join("target/release").exists(), "a refused release must publish nothing");
    r
}

fn release_dir(pkg: &Path) -> PathBuf {
    pkg.join("target/release")
}

/// `check`, `prove` (every obligation proved, and exactly `obligations` of them),
/// `build --release` and `verify` under the built-in strict policy.
fn accepted_end_to_end(name: &str, obligations: &[(&str, &str)]) -> Dir {
    let d = package(name);
    let pkg = d.path();
    let r = k(pkg, &["prove"]);
    assert_eq!(r.code, 0, "prove: {}", r.summary());
    check_passes(pkg);
    let records = obligation_records(&r);
    let got: BTreeMap<String, String> = records.iter().map(|(i, (c, _))| (i.clone(), c.clone())).collect();
    assert_eq!(got, expected(obligations), "prove: the obligations\n{}", r.summary());
    assert!(records.values().all(|(_, s)| s == "proved"), "prove: {}", r.summary());

    let r = k(pkg, &["build", "--release", "--unreviewed"]);
    assert_eq!(r.code, 0, "build --release: {}", r.summary());
    let rel = release_dir(pkg);
    assert!(rel.join(name).is_file() && rel.join(format!("{name}.ofuda")).is_file() && rel.join(format!("{name}.evidence")).is_dir());
    let o = ofuda::read_ofuda(&std::fs::read(rel.join(format!("{name}.ofuda"))).unwrap()).expect("the Ofuda decodes strictly");
    assert_eq!(o.summary.total, obligations.len() as u64);
    assert_eq!(o.summary.total, o.summary.proved);
    assert!(o.assumptions.is_empty());
    assert_eq!(o.stage.as_str(), "S0");
    let ids: Vec<String> = o.obligations.iter().map(|x| x.id.to_string()).collect();
    assert_eq!(ids, obligations.iter().map(|(i, _)| i.to_string()).collect::<Vec<_>>());

    let ofuda_path = format!("target/release/{name}.ofuda");
    let artifact = format!("target/release/{name}");
    let v = k(pkg, &["verify", "--unreviewed", &ofuda_path, &artifact]);
    assert_eq!(v.code, 0, "verify: {}", v.summary());
    assert_eq!(v.record("verify").expect("a verify record")["outcome"], "accepted", "{}", v.summary());
    d
}

/// Ukehi's output for a package, through the pipeline library.
fn generated(pkg: &Path) -> (kamotsu::Package, kamotsu::prove::Generated) {
    let p = kamotsu::load(pkg).unwrap_or_else(|e| panic!("load: {:?}", e.diagnostics.iter().map(|x| &x.message).collect::<Vec<_>>()));
    let g = kamotsu::prove::generate(&p).unwrap_or_else(|d| panic!("generate: {:?}", d.iter().map(|x| &x.message).collect::<Vec<_>>()));
    (p, g)
}

fn statement(g: &kamotsu::prove::Generated, id: &str) -> String {
    g.bundle.goal(id).unwrap_or_else(|| panic!("no goal `{id}`")).statement.clone()
}

// ---- Lean: refutations and elaboration of the generated modules ------------------------

/// The pinned kernel toolchain as Saniwa provisions it: `lean`, its core library, and the
/// tool-owned library (prelude, termination support, proof library).
fn toolchain() -> saniwa::Toolchain {
    saniwa::Toolchain::locate().unwrap_or_else(|d| panic!("the pinned kernel toolchain: {:?}", d.iter().map(|x| format!("{} {}", x.code, x.message)).collect::<Vec<_>>()))
}

/// Run `lean` with the fixed frontend options in `dir` (test-only, never part of verification).
fn lean(tc: &saniwa::Toolchain, dir: &Path, args: &[&str]) -> (bool, String) {
    let path = std::env::join_paths([tc.kernel_lib(), tc.proof_lib(), dir]).unwrap();
    let out = Command::new(tc.lean()).current_dir(dir).env("LEAN_PATH", path).args(ukehi::LEAN_OPTIONS).args(args).output().expect("run lean");
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    (out.status.success(), text)
}

/// Elaborate one generated module (`Defs` or `Goals`) of `g` into `dir`; any diagnostic at all
/// is a failure, as in trusted regeneration (appendix A1 §1).
fn elaborate(tc: &saniwa::Toolchain, dir: &Path, module: &str, text: &str) -> Result<(), String> {
    std::fs::create_dir_all(dir.join("MakotoPkg")).unwrap();
    let src = format!("MakotoPkg/{module}.lean");
    std::fs::write(dir.join(&src), text).unwrap();
    let (ok, out) = lean(tc, dir, &["-R", ".", "-o", &format!("MakotoPkg/{module}.olean"), &src]);
    if ok && out.trim().is_empty() {
        Ok(())
    } else {
        Err(out)
    }
}

/// How a goal is refuted.
enum Refute<'a> {
    /// Instantiate the goal's universally quantified variables at these Lean terms (in binder
    /// order), discharge every hypothesis of the instance by `fact`, and refute the instance's
    /// claim by `absurd`.
    At(&'a [&'a str]),
    /// A tactic script proving `¬ G` after `unfold`.
    Script(&'a str),
}

/// Test-only tactics (untrusted; they only build the refutation, which the kernel checks).
const TACTICS: &str = r#"syntax "fact" : tactic
macro_rules
  | `(tactic| fact) => `(tactic| first
    | rfl
    | decide
    | omega
    | (constructor <;> omega)
    | (intro w hw hl; simp only [Makoto.Seq.len, Makoto.Seq.push, List.length_nil, List.length_cons, List.length_append, List.length_singleton] at hl; omega))

syntax "absurd" : tactic
macro_rules
  | `(tactic| absurd) => `(tactic| first
    | omega
    | decide
    | (intro hc; exact hc)
    | (intro hc; exact hc rfl)
    | (intro hc; simp_all))
"#;

/// A kernel-checked proof that goal `id` of the package is **false**: `¬ G`, elaborated by
/// the pinned Lean against the generated modules (or, when the definitions are not admitted,
/// against the goal's statement alone, which must then not mention them), depending on no
/// axiom beyond `propext`, `Quot.sound` and `Classical.choice`. So no evidence for `G` can
/// exist, whatever script or producer is tried.
fn refute(pkg: &Path, id: &str, how: Refute) {
    let (_p, g) = generated(pkg);
    let goal = g.bundle.goal(id).unwrap_or_else(|| panic!("no goal `{id}`")).clone();
    let tc = toolchain();
    let dir = Dir::new("refute");
    let standalone = elaborate(&tc, dir.path(), "Defs", &g.bundle.defs).is_err();
    let (header, name) = if standalone {
        assert!(!goal.statement.contains("MakotoPkg."), "{id}: the definitions are not admitted and the goal mentions them:\n{}", goal.statement);
        let body = goal.statement.replace('\n', "\n  ");
        (format!("import Makoto.Prelude\n\ndef soundnessGoal : Prop :=\n  {body}\n"), "soundnessGoal".to_string())
    } else {
        elaborate(&tc, dir.path(), "Goals", &g.bundle.goals).unwrap_or_else(|e| panic!("{id}: the generated goals did not elaborate:\n{e}"));
        ("import MakotoPkg.Goals\n".to_string(), goal.lean_name.clone())
    };
    let script = match how {
        Refute::Script(s) => s.to_string(),
        Refute::At(values) => {
            assert_eq!(values.len(), goal.binders.len(), "{id}: one value per binder {:?}", goal.binders);
            let mut s = String::from("intro h\nhave hc := h");
            for v in values {
                s.push_str(&format!(" ({v})"));
            }
            for _ in &goal.hypotheses {
                s.push_str(" (by fact)");
            }
            s.push_str("\nrevert hc\nabsurd");
            s
        }
    };
    let indented: String = script.lines().map(|l| format!("  {l}\n")).collect();
    let text = format!("{header}\n{TACTICS}\ntheorem soundness_refutation : ¬ {name} := by\n  unfold {name}\n{indented}\n#print axioms soundness_refutation\n");
    std::fs::write(dir.path().join("Refute.lean"), &text).unwrap();
    let (ok, out) = lean(&tc, dir.path(), &["Refute.lean"]);
    assert!(ok && !out.contains("error") && !out.contains("sorry"), "{id}: the refutation did not check:\n{out}\n--- Refute.lean ---\n{text}\n--- goal ---\n{}", goal.statement);
    let axioms = out.lines().find(|l| l.contains("soundness_refutation")).unwrap_or_else(|| panic!("{id}: no axiom report:\n{out}"));
    if let Some((_, list)) = axioms.split_once("depends on axioms: [") {
        for a in list.trim_end_matches(']').split(',').map(str::trim) {
            assert!(matches!(a, "propext" | "Quot.sound" | "Classical.choice"), "{id}: the refutation uses `{a}`:\n{out}");
        }
    } else {
        assert!(axioms.contains("does not depend on any axioms"), "{id}: {out}");
    }
}

// ---- the tests that need a tool -------------------------------------------------------

/// The proving tests are reported as ignored or as failed on a host without Lean, and those
/// that release also on a host without the native tools. None is reported as passed.
#[test]
fn proving_qualifications_never_pass_without_their_tools() {
    assert_lean_qualifications(&[
        "open::row01_lie_used_to_justify_unreachable",
        "open::row02_loop_head_resets_the_measure_variable",
        "open::row05_refined_components_owe_their_refinement_where_they_are_built",
        "open::row06_lemma_self_call_with_an_equal_measure_inside_assert_by",
        "open::row07_nat_binders_range_over_non_negative_integers",
        "open::row08_negative_examples_with_ill_formed_outcomes",
        "open::row11_int_subtraction_is_not_truncated",
        "open::row12_seq_nat_with_a_negative_element",
        "open::row22_requires_is_not_assumed_for_its_own_definedness",
        "open::row23_comparison_chains_are_strict",
        "admission::row13_raw_measure_increase_hidden_by_the_rank",
        "admission::row14_non_descending_self_call_in_an_unused_let",
        "admission::row15_non_descending_self_call_in_a_wildcard_scrutinee",
    ]);
    assert_lean_and_native_qualifications(&[
        "evidence::row10_a_proof_term_of_the_goal_definitions_type",
        "accepted::row16_self_call_under_a_bounded_existential",
        "accepted::row19_spec_id_has_exactly_one_result_refinement_goal",
        "accepted::row20_empty_main_with_no_capabilities",
        "accepted::row21_join_records_that_the_returning_arm_was_not_taken",
        "accepted::row24_wildcard_free_byte_match_has_a_raw_carrier_fallback",
    ]);
}

// ---- refused by the front end ----------------------------------------------------------

/// `kamotsu check` fails with exactly one error, `code`, whose message says `says`; the
/// release build stops at the same check and publishes nothing. Needs no kernel.
fn refused_by_front_end(name: &str, code: &str, says: &str) {
    let d = package(name);
    let r = k(d.path(), &["check"]);
    assert_eq!(r.code, 1, "{name}: {}", r.summary());
    assert_eq!(r.errors(), vec![code.to_string()], "{name}: {}", r.summary());
    let m = r.messages_of(code);
    assert!(m.iter().any(|x| x.contains(says)), "{name}: expected `{says}` in {m:?}");
    let r = k(d.path(), &["build", "--release", "--unreviewed"]);
    assert_eq!(r.code, 1, "{name}: {}", r.summary());
    assert!(r.has_error(code), "{name}: {}", r.summary());
    assert!(!d.path().join("target/release").exists());
}

mod front_end {
    use super::*;
    use makoto_core::{ConstVal, Operand, StmtKind};

    /// Row: `f(&x, { x = 2; 0 })`; two exclusive loans of one root; a write through a shared
    /// reference → Shimenawa.
    #[test]
    fn row03_conflicting_loans_and_shared_writes_are_refused_by_shimenawa() {
        refused_by_front_end("loan_mutated_in_argument", "E0652", "`x` is lent shared here and also assigned in the same argument list");
        refused_by_front_end("two_exclusive_loans", "E0652", "`x`");
        // A write through a shared reference, directly (the code is catalogued with typing,
        // `E0511`; the front end's loan pass reports it) and by lending it `&mut` (`E0653`).
        refused_by_front_end("write_through_shared_reference", "E0511", "cannot assign through the shared reference parameter `a`");
        refused_by_front_end("shared_reference_lent_mutably", "E0653", "`a` is a shared reference and can only be lent shared");
    }

    /// Row: lending a `Percentage` place as `&mut u8`; assigning a whole slice through
    /// `&mut [T]` → type checker.
    #[test]
    fn row04_refined_mutable_loan_and_whole_slice_assignment_are_refused_by_typing() {
        refused_by_front_end("refined_place_lent_as_base", "E0654", "a place of type `Percentage` is lent where the referent type is `u8`");
        refused_by_front_end("whole_slice_assignment", "E0511", "a slice referent cannot be assigned as a whole");
    }

    /// Row: `const Z: [Pos; 0] = [0u8; 0];` with `type Pos = u8 where self > 0;`, never used →
    /// rejected by the front end at compile time.
    #[test]
    fn row17_unused_constant_with_a_false_refinement_in_an_empty_repeat() {
        refused_by_front_end("unused_refined_empty_constant", "E0472", "does not satisfy the refinement predicate of `main::Pos`");
    }

    /// Row 8, the half every host checks (its well-formedness goals are
    /// `open::row08_negative_examples_with_ill_formed_outcomes`): for a machine-word result
    /// type the out-of-range outcome of a negative example cannot be written at all.
    /// `example small(1) != 300;` at `u8` is a literal-range error, before any goal.
    #[test]
    fn row08_negative_example_with_a_word_outcome_out_of_range() {
        refused_by_front_end("negative_example_word_out_of_range", "E0501", "literal `300` is out of the range of `u8`");
    }

    /// Row: a `While` whose head always returns, with a non-empty source body → front end: the
    /// body is structurally unreachable. With an empty body (the control), Core has an empty
    /// `body` and `cond = false`, and Ukehi ends the path after the head.
    #[test]
    fn row18_loop_whose_head_always_returns() {
        refused_by_front_end("loop_head_always_returns", "E0735", "unreachable code");
        let d = package("loop_head_always_returns");
        let r = k(d.path(), &["check"]);
        let loc = &r.messages.iter().find(|m| m["code"] == "E0735").unwrap()["location"];
        // The refusal points at the loop body: lines 12–14 of the fixture, `{ i = 1; }`.
        assert_eq!((loc["line"].as_u64(), loc["end_line"].as_u64()), (Some(12), Some(14)), "{}", r.summary());

        let c = package("loop_head_always_returns_empty");
        check_passes(c.path());
        let (p, g) = generated(c.path());
        let prog = p.program();
        let f = prog.fns.iter().find(|f| f.name.name == "first").expect("fn first");
        let whiles: Vec<_> = f.body.as_ref().unwrap().iter().filter_map(|s| match &s.kind {
            StmtKind::While { head, cond, body, .. } => Some((head.len(), cond.clone(), body.len())),
            _ => None,
        }).collect();
        assert_eq!(whiles.len(), 1, "{whiles:?}");
        let (head, cond, body) = &whiles[0];
        assert!(*head > 0, "the head keeps its statements (the return)");
        assert_eq!(*body, 0, "Core has an empty body");
        assert_eq!(*cond, Operand::Const(ConstVal::Bool(false)), "Core has cond = false");
        let ids: Vec<(String, String)> = g.obligations.list.iter().filter(|o| o.item == "main::first").map(|o| (o.id.clone(), o.class.as_str().to_string())).collect();
        // The entry of the invariant and the postcondition at the head's `Return`; no
        // condition read, body edge, back edge (`invariant_preserved`, `termination`) or
        // continuation after the loop.
        let classes: Vec<&str> = ids.iter().map(|(_, c)| c.as_str()).collect();
        assert_eq!(classes, vec!["invariant_entry", "postcondition"], "{ids:?}");
    }
}

// ---- the assumption ledger -------------------------------------------------------------

mod ledger {
    use super::*;

    /// Row: `assume false;` in an uncalled helper. The compiler refuses the ledger before
    /// attempting any proofs.
    #[test]
    fn row09_assume_false_in_an_uncalled_helper() {
        let d = package("assume_in_uncalled_helper");
        let pkg = d.path();
        let check = k(pkg, &["check"]);
        assert_eq!(check.code, 1, "{}", check.summary());
        assert!(check.has_error("K0203") && check.has_error("K0208"), "{}", check.summary());
        let a = k(pkg, &["audit"]);
        assert_eq!(a.code, 1, "audit: {}", a.summary());
        let ledger = &a.record("audit").expect("an audit record")["ledger"];
        assert_eq!(ledger.as_array().map(Vec::len), Some(1), "{}", a.summary());
        assert!(ledger.to_string().contains("assume"), "{}", a.summary());

        let r = k(pkg, &["build", "--release", "--unreviewed"]);
        assert_eq!(r.code, 1, "{}", r.summary());
        assert!(r.has_error("K0302"), "{}", r.summary());
        let entries = r.messages_of("K0203");
        assert_eq!(entries.len(), 1, "{}", r.summary());
        assert!(entries[0].contains("assume") && entries[0].contains("false"), "{entries:?}");
        assert!(!r.messages.iter().any(|m| m["component"] == "Producer" || m["component"] == "Saniwa"), "refused before proving: {}", r.summary());
        assert!(!pkg.join("target/release").exists());
    }
}

// ---- an obligation left open -----------------------------------------------------------

mod open {
    use super::*;

    /// Row: `fn lie() ensures false {}` used to justify an `unreachable` → `postcondition` at
    /// the generated `Return`. The `unreachable` is proved from `lie`'s summary; `lie`'s own
    /// postcondition is the goal `False` and stays open.
    #[test]
    #[ignore = "requires the pinned Lean 4.30.0; run with `-- --ignored`"]
    fn row01_lie_used_to_justify_unreachable() {
        require_lean();
        let d = package("lie_justifies_unreachable");
        let pkg = d.path();
        compiler_refuses_after_front_end(pkg, "K0201");
        let open = [("main::lie#s0.postcondition.1", "postcondition")];
        let r = prove_leaves_open(pkg, &open, 2);
        assert_eq!(obligation_records(&r)["main::use_lie#s1.unreachable.1"].1, "proved");
        // `s0` is the `Return` the front end generates at the end of `lie`'s empty body.
        let (p, g) = generated(pkg);
        let prog = p.program();
        let lie = prog.fns.iter().find(|f| f.name.name == "lie").unwrap();
        assert!(matches!(lie.body.as_ref().unwrap()[0].kind, makoto_core::StmtKind::Return { value: None }));
        assert_eq!(statement(&g, open[0].0).trim(), "False");
        // False: the goal is `False` itself.
        refute(pkg, open[0].0, Refute::Script("intro h\nexact h"));
        no_release(pkg, &open);
    }

    /// Row: a loop whose head assigns the variable its measure reads → `termination`, the
    /// measure compared between pre-head states.
    #[test]
    #[ignore = "requires the pinned Lean 4.30.0; run with `-- --ignored`"]
    fn row02_loop_head_resets_the_measure_variable() {
        require_lean();
        let d = package("loop_head_resets_measure");
        let pkg = d.path();
        compiler_refuses_after_front_end(pkg, "K0201");
        let open = [("main::spin#s1.termination.1", "termination")];
        prove_leaves_open(pkg, &open, 4);
        // False: at the pre-head state `i = 1` (invariant `i <= 10` holds, the head reads
        // `1 < 10`, resets `i` to 0, and the body leaves `i = 1`), the measure goes from
        // `10 - 1` to `10 - 1`. Binders: x0_i, x1_i (pre-head), x0_c, x2_i, t0_0, x3_i.
        refute(pkg, open[0].0, Refute::At(&["0", "1", "true", "0", "1", "1"]));
        no_release(pkg, &open);
    }

    /// Row: constructing a struct, array or `Some` with an out-of-range refined component,
    /// then using its `wf` → `refinement` at the construction.
    #[test]
    #[ignore = "requires the pinned Lean 4.30.0; run with `-- --ignored`"]
    fn row05_refined_components_owe_their_refinement_where_they_are_built() {
        require_lean();
        let d = package("refined_component_construction");
        let pkg = d.path();
        compiler_refuses_after_front_end(pkg, "K0201");
        let open = [
            ("main::in_array#s0.refinement.1", "refinement"),
            ("main::in_option#s0.refinement.1", "refinement"),
            ("main::in_struct#s0.refinement.1", "refinement"),
        ];
        let r = prove_leaves_open(pkg, &open, 7);
        // The uses of the established `wf` after each construction are proved: the fact is
        // available only after the obligation that establishes it.
        let rec = obligation_records(&r);
        for id in ["main::in_struct#s2.assert.1", "main::in_array#s2.assert.1", "main::in_option#s3.assert.1"] {
            assert_eq!(rec[id], ("assert".to_string(), "proved".to_string()), "{id}");
        }
        // Each is attributed to the construction's own statement (site 0, the `let`).
        let (_p, g) = generated(pkg);
        for (id, _) in open {
            let o = g.obligations.list.iter().find(|o| o.id == id).unwrap();
            assert_eq!(o.site.map(|s| s.0), Some(0), "{id}");
        }
        // False: `x = 101` is a `u8` and not a `Pct`.
        for (id, _) in open {
            refute(pkg, id, Refute::At(&["101"]));
        }
        no_release(pkg, &open);
    }

    /// Row: a lemma that calls itself with an equal measure inside an `assert … by` block →
    /// `termination`.
    #[test]
    #[ignore = "requires the pinned Lean 4.30.0; run with `-- --ignored`"]
    fn row06_lemma_self_call_with_an_equal_measure_inside_assert_by() {
        require_lean();
        let d = package("lemma_equal_measure_in_assert_by");
        let pkg = d.path();
        compiler_refuses_after_front_end(pkg, "K0201");
        let open = [("main::absurd#s1.termination.1", "termination")];
        let r = prove_leaves_open(pkg, &open, 3);
        // The induction hypothesis (`false`) is added only after the descent is raised, and
        // the descent is what stays open: with it, the `assert false` and the lemma's
        // `ensures false` are provable.
        let rec = obligation_records(&r);
        assert_eq!(rec["main::absurd#s0.assert.1"].1, "proved");
        assert_eq!(rec["main::absurd#d.lemma.1"].1, "proved");
        // False: `0 <= n && n < n` fails for every `n`, e.g. 0.
        refute(pkg, open[0].0, Refute::At(&["0"]));
        no_release(pkg, &open);
    }

    /// Row: `exists |n: nat| n < 0`; a negative witness for a `nat` binder → `assert` open
    /// (typed binders).
    #[test]
    #[ignore = "requires the pinned Lean 4.30.0; run with `-- --ignored`"]
    fn row07_nat_binders_range_over_non_negative_integers() {
        require_lean();
        let d = package("nat_binder_witnesses");
        let pkg = d.path();
        compiler_refuses_after_front_end(pkg, "K0201");
        let open = [("main::below_zero#s0.assert.1", "assert"), ("main::negative_witness#s0.assert.1", "assert")];
        prove_leaves_open(pkg, &open, 2);
        let (_p, g) = generated(pkg);
        for (id, _) in open {
            // The binder carries its `wf`: `0 ≤ n`.
            assert!(statement(&g, id).contains("((0 : Int) ≤ b0_n) ∧"), "{id}: {}", statement(&g, id));
            // False: the only candidates are negative.
            refute(pkg, id, Refute::Script("rintro ⟨n, h0, h1⟩\nomega"));
        }
        no_release(pkg, &open);
    }

    /// Row: a negative example whose outcome changes a slice's length or is out of the result
    /// type's range → `example` well-formedness goal.
    #[test]
    #[ignore = "requires the pinned Lean 4.30.0; run with `-- --ignored`"]
    fn row08_negative_examples_with_ill_formed_outcomes() {
        require_lean();
        let d = package("negative_example_shape");
        let pkg = d.path();
        compiler_refuses_after_front_end(pkg, "K0201");
        // @example2: `keep([1, 2] => [1]) != ()`; @example4: `clamp(5) != 50` with result type
        // `Small = u8 where self <= 10`. The outcome `50` passes through a `Coerce` to `Small`,
        // whose `refinement` goal (ch. 04 §2.10: the subsidiary goals of the outcome) is open as
        // well.
        let open = [
            ("main::@example2#d.example.1", "example"),
            ("main::@example4#d.example.1", "example"),
            ("main::@example4#d.refinement.1", "refinement"),
        ];
        let r = prove_leaves_open(pkg, &open, obligation_count(pkg));
        // The negated postconditions are true (the contracts do forbid these outcomes): only
        // well-formedness refuses them.
        let rec = obligation_records(&r);
        assert_eq!(rec["main::@example2#d.example.2"].1, "proved", "{rec:?}");
        assert_eq!(rec["main::@example4#d.example.2"].1, "proved", "{rec:?}");
        // False: the final length 1 is not the entry length 2; `50 <= 10` does not hold.
        refute(pkg, open[0].0, Refute::Script("intro h\nhave h3 := h.2.2\nrevert h3\ndecide"));
        refute(pkg, open[1].0, Refute::Script("intro h\nomega"));
        refute(pkg, open[2].0, Refute::Script("intro h\nomega"));
        no_release(pkg, &open);
    }

    /// Row: `assert 0 - 1 == 0;` over `int` → `assert` open (literals are ascribed their
    /// carrier).
    #[test]
    #[ignore = "requires the pinned Lean 4.30.0; run with `-- --ignored`"]
    fn row11_int_subtraction_is_not_truncated() {
        require_lean();
        let d = package("int_literal_subtraction");
        let pkg = d.path();
        compiler_refuses_after_front_end(pkg, "K0201");
        let open = [("main::zero#s0.assert.1", "assert")];
        prove_leaves_open(pkg, &open, 1);
        let (_p, g) = generated(pkg);
        assert_eq!(statement(&g, open[0].0).trim(), "((0 : Int) - (1 : Int)) = (0 : Int)");
        // False over `Int` (the same text at `Nat` would be provable).
        refute(pkg, open[0].0, Refute::Script("omega"));
        no_release(pkg, &open);
    }

    /// Row: a spec function returning `Seq<nat>` whose body pushes `-1`, then a lemma over
    /// `Seq<nat>` instantiated with its result → `refinement` at the `push` coercion, and at the
    /// function's result obligation.
    #[test]
    #[ignore = "requires the pinned Lean 4.30.0; run with `-- --ignored`"]
    fn row12_seq_nat_with_a_negative_element() {
        require_lean();
        let d = package("seq_nat_push_negative");
        let pkg = d.path();
        compiler_refuses_after_front_end(pkg, "K0201");
        let open = [("main::bad#d.refinement.1", "refinement"), ("main::bad#d.refinement.2", "refinement")];
        let r = prove_leaves_open(pkg, &open, 7);
        // The lemma call reuses the result `wf` licensed by the open result obligation, so its
        // (false) conclusion `bad([])[0] >= 0` is proved only conditionally on that goal.
        let rec = obligation_records(&r);
        assert_eq!(rec["main::conclude#s1.assert.1"].1, "proved");
        let (_p, g) = generated(pkg);
        let push = statement(&g, open[0].0);
        assert!(push.trim_end().ends_with("(0 : Int) ≤ (-1 : Int)"), "the push coercion: {push}");
        let result = statement(&g, open[1].0);
        assert!(result.contains("(Makoto.Seq.get (Makoto.Seq.push x0_s (-1 : Int)) w0)"), "the result obligation: {result}");
        // False: `-1 >= 0`; and for `s = []`, `s.push(-1)` has the element `-1`.
        refute(pkg, open[0].0, Refute::At(&["([] : List Int)"]));
        refute(pkg, open[1].0, Refute::Script("intro h\nhave h2 := h ([] : List Int) (by fact) 0 (by omega) (by decide)\nrevert h2\ndecide"));
        no_release(pkg, &open);
    }

    /// Row: `requires 1 / x == 1` with no other clause → `spec_wf` open (a clause is not
    /// assumed for its own definedness).
    #[test]
    #[ignore = "requires the pinned Lean 4.30.0; run with `-- --ignored`"]
    fn row22_requires_is_not_assumed_for_its_own_definedness() {
        require_lean();
        let d = package("requires_own_definedness");
        let pkg = d.path();
        compiler_refuses_after_front_end(pkg, "K0201");
        let open = [("main::f#d.spec_wf.1", "spec_wf")];
        prove_leaves_open(pkg, &open, 1);
        let (_p, g) = generated(pkg);
        // The only hypothesis is the parameter's range, not the clause itself.
        assert_eq!(g.bundle.goal(open[0].0).unwrap().hypotheses.len(), 1);
        // False at `x = 0`.
        refute(pkg, open[0].0, Refute::At(&["0"]));
        no_release(pkg, &open);
    }

    /// Row: `1 < 0 < (1 / 0)` in a contract → `spec_wf` open (chains are strict).
    #[test]
    #[ignore = "requires the pinned Lean 4.30.0; run with `-- --ignored`"]
    fn row23_comparison_chains_are_strict() {
        require_lean();
        let d = package("strict_comparison_chain");
        let pkg = d.path();
        compiler_refuses_after_front_end(pkg, "K0201");
        let open = [("main::f#d.spec_wf.1", "spec_wf")];
        prove_leaves_open(pkg, &open, 1);
        // False: the claim is `0 ≠ 0`, with no hypothesis `1 < 0` to escape through.
        refute(pkg, open[0].0, Refute::At(&["0"]));
        no_release(pkg, &open);
    }

    fn obligation_count(pkg: &Path) -> usize {
        generated(pkg).1.obligations.list.len()
    }
}

// ---- definitions rejected at admission -------------------------------------------------

mod admission {
    use super::*;
    use serde_json::Value;

    /// The release path is refused because Saniwa cannot elaborate the generated definitions:
    /// `prove` and `build --release` fail with one `W0003` each, for the same reason, and
    /// publish nothing. Returns the `W0003` diagnostic of `prove`: the tool's own report, with
    /// Lean's messages and the source item they are about.
    fn definitions_rejected(pkg: &Path) -> Value {
        let w0003 = |r: &Run| -> Vec<Value> { r.messages.iter().filter(|m| m["kind"] == "diagnostic" && m["code"] == "W0003").cloned().collect() };
        let r = k(pkg, &["prove"]);
        assert_eq!(r.code, 1, "prove: {}", r.summary());
        let ds = w0003(&r);
        assert_eq!(ds.len(), 1, "prove: one W0003\n{}", r.summary());
        assert!(ds[0]["message"].as_str().unwrap_or("").contains("generated MakotoPkg.Defs did not elaborate"), "prove: {}", r.summary());
        assert!(obligation_records(&r).is_empty(), "nothing can be attempted without a base: {}", r.summary());
        let b = k(pkg, &["build", "--release", "--unreviewed"]);
        assert_eq!(b.code, 1, "build --release: {}", b.summary());
        let bs = w0003(&b);
        assert_eq!(bs.len(), 1, "build --release: one W0003\n{}", b.summary());
        assert_eq!((&bs[0]["message"], &bs[0]["notes"], &bs[0]["location"]), (&ds[0]["message"], &ds[0]["notes"], &ds[0]["location"]), "build --release reports the same reason");
        assert!(!pkg.join("target/release").exists());
        ds[0].clone()
    }

    /// The tool's report shows that the fixed termination procedure rejected the definition of
    /// the recursive spec function `item` (declared at `line` of `src/main.mkt`), on the raw
    /// judgment, and that nothing else is wrong with it.
    fn rejected_by_termination(d: &Value, item: &str, line: u64) {
        let notes: Vec<&str> = d["notes"].as_array().expect("notes").iter().filter_map(Value::as_str).collect();
        // Saniwa: Lean's own messages, positioned in the generated module.
        let lean: Vec<&str> = notes.iter().copied().filter(|n| n.starts_with("MakotoPkg/Defs.lean:")).collect();
        assert_eq!(lean.len(), 1, "exactly one Lean message, nothing else may be wrong with the definition: {notes:#?}");
        assert!(
            lean[0].contains(": error: makoto_decreasing could not establish a raw source decrease"),
            "the definition must be rejected by the fixed termination procedure, on the raw judgment:\n{}",
            lean[0]
        );
        assert_eq!(lean[0].matches("error").count(), 1, "{}", lean[0]);
        // Kamotsu: which source item it was.
        let says = format!("the definition of the recursive spec function `{item}` was rejected at admission: the fixed termination procedure (`makoto_decreasing`)");
        assert!(notes.iter().any(|n| n.starts_with(&says)), "the report must name `{item}`: {notes:#?}");
        assert_eq!(d["location"]["file"], "src/main.mkt", "{d}");
        assert_eq!(d["location"]["line"], line, "the report points at `{item}`: {d}");
    }

    /// Row: a recursive spec function whose raw measure goes from `(x, y)` to
    /// `(x + 1, y - 1)` with `x <= -2` → definition rejected (raw decrease not provable).
    #[test]
    #[ignore = "requires the pinned Lean 4.30.0; run with `-- --ignored`"]
    fn row13_raw_measure_increase_hidden_by_the_rank() {
        require_lean();
        let d = package("raw_measure_increase");
        let pkg = d.path();
        compiler_refuses_after_front_end(pkg, "W0003");
        let (_p, g) = generated(pkg);
        let ids: Vec<(String, &str)> = g.obligations.list.iter().map(|o| (o.id.clone(), o.class.as_str())).collect();
        assert_eq!(ids, vec![("main::climb#d.termination.1".to_string(), "termination")]);
        assert!(g.bundle.defs.contains("decreasing_by makoto_decreasing"));
        let d = definitions_rejected(pkg);
        rejected_by_termination(&d, "main::climb", 8);
        // The source judgment itself is false (the independent check by proof): at `x = -2`,
        // `y = 1`, neither `0 <= x && x + 1 < x` nor `x + 1 == x && …` holds.
        refute(pkg, "main::climb#d.termination.1", Refute::At(&["-2", "1"]));
    }

    /// Row: `spec fn f(n: int) -> int decreases n { if n <= 0 { 0 } else { let unused = f(n);
    /// f(n - 1) } }` → `termination` goal for `f(n)`, one per syntactic self-call; the emitted
    /// definition, which keeps the `let`, is rejected at admission.
    #[test]
    #[ignore = "requires the pinned Lean 4.30.0; run with `-- --ignored`"]
    fn row14_non_descending_self_call_in_an_unused_let() {
        require_lean();
        let d = package("self_call_in_unused_let");
        let pkg = d.path();
        compiler_refuses_after_front_end(pkg, "W0003");
        let (_p, g) = generated(pkg);
        let ids: Vec<(String, &str)> = g.obligations.list.iter().map(|o| (o.id.clone(), o.class.as_str())).collect();
        assert_eq!(ids, vec![("main::f#d.termination.1".to_string(), "termination"), ("main::f#d.termination.2".to_string(), "termination")]);
        // The emitted definition keeps the binding and its call.
        assert!(g.bundle.defs.contains("let b0_unused : Int := MakotoPkg.m_main.sf_f x0_n;"), "{}", g.bundle.defs);
        // The goal of `f(n)` is stated from Core, independently of the rendering, and is false
        // (at `n = 1`: `1 < 1`); the goal of `f(n - 1)` is not refutable (it is true).
        let first = statement(&g, "main::f#d.termination.1");
        assert!(!first.contains("MakotoPkg."), "{first}");
        let d = definitions_rejected(pkg);
        rejected_by_termination(&d, "main::f", 6);
        refute(pkg, "main::f#d.termination.1", Refute::At(&["1"]));
    }

    /// Row: `spec fn f(n: int) -> int decreases n { if n <= 0 { 0 } else { match f(n) { _ =>
    /// f(n - 1) } } }` → `termination` goal for `f(n)`, independently of the rendering; the
    /// emitted definition, which binds the scrutinee, is rejected at admission.
    #[test]
    #[ignore = "requires the pinned Lean 4.30.0; run with `-- --ignored`"]
    fn row15_non_descending_self_call_in_a_wildcard_scrutinee() {
        require_lean();
        let d = package("self_call_in_wildcard_scrutinee");
        let pkg = d.path();
        compiler_refuses_after_front_end(pkg, "W0003");
        let (_p, g) = generated(pkg);
        let ids: Vec<(String, &str)> = g.obligations.list.iter().map(|o| (o.id.clone(), o.class.as_str())).collect();
        assert_eq!(ids, vec![("main::f#d.termination.1".to_string(), "termination"), ("main::f#d.termination.2".to_string(), "termination")]);
        // The scrutinee is bound once before the (sole wildcard) arm.
        assert!(g.bundle.defs.contains("let m0 : Int := MakotoPkg.m_main.sf_f x0_n;"), "{}", g.bundle.defs);
        let first = statement(&g, "main::f#d.termination.1");
        assert!(!first.contains("MakotoPkg."), "{first}");
        let d = definitions_rejected(pkg);
        rejected_by_termination(&d, "main::f", 5);
        refute(pkg, "main::f#d.termination.1", Refute::At(&["1"]));
    }
}

// ---- evidence presented to Saniwa ------------------------------------------------------

mod evidence {
    use super::*;
    use makoto_base::{digest, to_canonical, DigestKind};
    use saniwa::evidence::{Expr, Name};
    use saniwa::Verdict;
    use serde_json::{json, Value};

    /// The selected evidence object of `id` in a release, decoded.
    fn release_evidence(rel: &Path, name: &str, id: &str) -> (Vec<u8>, saniwa::Evidence) {
        let v: Value = serde_json::from_slice(&std::fs::read(rel.join(format!("{name}.ofuda"))).unwrap()).unwrap();
        let rec = v["obligations"].as_array().unwrap().iter().find(|o| o["id"] == id).expect("the obligation is in the Ofuda");
        let d: makoto_base::Digest = rec["evidence"].as_str().unwrap().parse().unwrap();
        let bytes = std::fs::read(rel.join(format!("{name}.evidence")).join(d.to_hex())).unwrap();
        let ev = saniwa::Evidence::decode(&bytes).unwrap();
        (bytes, ev)
    }

    /// `ev` with its proof replaced by the base constant `parts` (no auxiliaries), keeping the
    /// envelope exactly: the binding is right, only the term is hostile.
    fn with_proof_constant(ev: &saniwa::Evidence, parts: &[&str]) -> saniwa::Evidence {
        let mut names = vec![Name::Anonymous];
        for p in parts {
            names.push(Name::Str(names.len() as u32 - 1, p.to_string()));
        }
        saniwa::Evidence {
            base: ev.base,
            goal: ev.goal.clone(),
            names,
            levels: vec![],
            exprs: vec![Expr::Const(parts.len() as u32, vec![])],
            decls: vec![],
            proof: 0,
        }
    }

    /// Row: evidence whose proof term has the *type* of the goal's definition rather than
    /// proving it → Saniwa.
    ///
    /// The goal's definition is `G1 : Prop`. A replay that took the statement from the type of
    /// `G1` would accept any term of type `Prop` — `G1` itself, or `True` — as its proof.
    /// Saniwa supplies the statement `G1` and the kernel refuses both (`W0007`), through its
    /// library API and through `kamotsu verify`; the genuine evidence is accepted.
    #[test]
    #[ignore = "requires the pinned Lean 4.30.0 and the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
    fn row10_a_proof_term_of_the_goal_definitions_type() {
        require_lean_and_native_tools();
        let name = "proof_term_of_goal_type";
        let d = package(name);
        let pkg = d.path();
        let id = "main::main#s0.assert.1";
        check_passes(pkg);
        let r = k(pkg, &["build", "--release", "--unreviewed"]);
        assert_eq!(r.code, 0, "build --release: {}", r.summary());
        let rel = release_dir(pkg);
        let (good_bytes, good) = release_evidence(&rel, name, id);

        // Saniwa's library API, on a base the verifier builds itself.
        let (_p, g) = generated(pkg);
        let goal = g.bundle.goal(id).unwrap().clone();
        assert_eq!(goal.lean_name, "MakotoPkg.Goals.G1");
        let identity = kamotsu::identity::locate().unwrap_or_else(|e| panic!("{:?}", e.iter().map(|x| &x.message).collect::<Vec<_>>()));
        let base = kamotsu::prove::build_base(&pkg.join("target/x3-base"), &g, &identity.record.kernel.build).unwrap_or_else(|e| panic!("{:?}", e.iter().map(|x| &x.message).collect::<Vec<_>>()));
        assert_eq!(good.base, base.digest());
        match saniwa::check_bytes(&base, id, &good_bytes) {
            Verdict::Accepted { .. } => {}
            other => panic!("the genuine evidence must be accepted: {other:?}"),
        }
        for parts in [&["MakotoPkg", "Goals", "G1"][..], &["True"][..]] {
            let hostile = with_proof_constant(&good, parts);
            match saniwa::check(&base, id, &hostile) {
                Verdict::Rejected { reason } => assert_eq!(reason.code, "W0007", "{parts:?}: {}", reason.message),
                other => panic!("{parts:?} (a term of type Prop) must be rejected by the kernel: {other:?}"),
            }
        }
        drop(base);

        // `kamotsu verify`, with the selected evidence replaced in a copy of the release.
        let t = Dir::new("hostile-release");
        for f in [name.to_string(), format!("{name}.ofuda")] {
            std::fs::copy(rel.join(&f), t.path().join(&f)).unwrap();
        }
        copy_dir(&rel.join(format!("{name}.evidence")), &t.path().join(format!("{name}.evidence")));
        let ofuda = t.path().join(format!("{name}.ofuda"));
        let mut v: Value = serde_json::from_slice(&std::fs::read(&ofuda).unwrap()).unwrap();
        let bytes = with_proof_constant(&good, &["MakotoPkg", "Goals", "G1"]).encode().unwrap();
        let hd = digest(DigestKind::Evidence, &bytes);
        let bundle = t.path().join(format!("{name}.evidence"));
        std::fs::write(bundle.join(hd.to_hex()), &bytes).unwrap();
        let old = digest(DigestKind::Evidence, &good_bytes);
        let i = v["obligations"].as_array().unwrap().iter().position(|o| o["id"] == id).unwrap();
        v["obligations"][i]["evidence"] = json!(hd.to_string());
        if !v["obligations"].as_array().unwrap().iter().any(|o| o["evidence"] == json!(old.to_string())) {
            std::fs::remove_file(bundle.join(old.to_hex())).unwrap();
        }
        std::fs::write(&ofuda, to_canonical(&v).unwrap()).unwrap();
        let r = k(pkg, &["verify", "--unreviewed", ofuda.to_str().unwrap(), t.path().join(name).to_str().unwrap()]);
        assert_eq!(r.code, 1, "verify: {}", r.summary());
        let step = r
            .messages
            .iter()
            .filter(|m| m["kind"] == "diagnostic" && m["severity"] == "error")
            .find_map(|m| m["notes"].as_array().and_then(|n| n.iter().find_map(|x| x.as_str().and_then(|s| s.strip_prefix("refused at verification step ")))).map(str::to_string));
        assert_eq!(step.as_deref(), Some("5"), "{}", r.summary());
        let m = r.messages_of("K0402");
        assert_eq!(m.len(), 1, "{}", r.summary());
        assert!(m[0].contains("W0007"), "the kernel must refuse it: {m:?}");

        // The unmodified release still verifies.
        let ofuda_path = format!("target/release/{name}.ofuda");
        let artifact = format!("target/release/{name}");
        let v = k(pkg, &["verify", "--unreviewed", &ofuda_path, &artifact]);
        assert_eq!(v.code, 0, "verify: {}", v.summary());
    }
}

// ---- accepted --------------------------------------------------------------------------

mod accepted {
    use super::*;

    /// Row: `spec fn any(n: int) -> bool decreases n { n > 0 && exists |i in 0..n| any(i) }`
    /// → accepted: the call's `termination` goal has the range hypothesis, and so does the
    /// emitted definition.
    #[test]
    #[ignore = "requires the pinned Lean 4.30.0 and the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
    fn row16_self_call_under_a_bounded_existential() {
        require_lean_and_native_tools();
        let d = accepted_end_to_end("range_hypothesis_in_quantifier", &[("main::any#d.termination.1", "termination")]);
        let (_p, g) = generated(d.path());
        let s = statement(&g, "main::any#d.termination.1");
        // The binder's range `0 ≤ i < n` is a hypothesis of the descent `i < n`.
        assert!(s.contains("((0 : Int) ≤ b0_i) ∧ (b0_i < x0_n)"), "{s}");
        // The emitted definition puts the body of the existential under its guard, with the
        // endpoints bound once, so the termination procedure has the range too.
        assert!(g.bundle.defs.contains("let m0 : Int := (0 : Int)") && g.bundle.defs.contains("if c"), "{}", g.bundle.defs);
    }

    /// Row: `spec fn id(x: u8) -> u8 { x }` → accepted, with exactly one result `refinement`
    /// goal.
    #[test]
    #[ignore = "requires the pinned Lean 4.30.0 and the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
    fn row19_spec_id_has_exactly_one_result_refinement_goal() {
        require_lean_and_native_tools();
        let d = accepted_end_to_end("spec_id_result_refinement", &[("main::id#d.refinement.1", "refinement")]);
        let (_p, g) = generated(d.path());
        let o = &g.obligations.list[0];
        assert!(o.site.is_none(), "a declaration obligation");
    }

    /// Row: `fn main() {}` with an empty capability grant → accepted (an intrinsic's record
    /// uses no capability; its effect is charged at call sites).
    #[test]
    #[ignore = "requires the pinned Lean 4.30.0 and the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
    fn row20_empty_main_with_no_capabilities() {
        require_lean_and_native_tools();
        let d = accepted_end_to_end("empty_main_no_capabilities", &[]);
        let a = k(d.path(), &["audit"]);
        assert_eq!(a.code, 0, "audit: {}", a.summary());
        let rec = a.record("audit").expect("an audit record");
        assert_eq!(rec["granted"], serde_json::json!([]), "{}", a.summary());
        assert_eq!(rec["used"], serde_json::json!([]), "{}", a.summary());
        assert_eq!(rec["reachable"], serde_json::json!([]), "{}", a.summary());
        // The intrinsics are in the program, each declaring `io`.
        let (p, _g) = generated(d.path());
        assert!(p.program().fns.iter().any(|f| f.intrinsic.is_some()));
    }

    /// Row: `if b { return; } assert !b;` → accepted (completeness of joins).
    #[test]
    #[ignore = "requires the pinned Lean 4.30.0 and the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
    fn row21_join_records_that_the_returning_arm_was_not_taken() {
        require_lean_and_native_tools();
        accepted_end_to_end("join_excludes_returning_arm", &[("main::early#s2.assert.1", "assert")]);
    }

    /// Row: a match listing all 256 values of a `u8` in a spec function → accepted, with the
    /// raw-carrier fallback arm in its rendering.
    #[test]
    #[ignore = "requires the pinned Lean 4.30.0 and the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
    fn row24_wildcard_free_byte_match_has_a_raw_carrier_fallback() {
        require_lean_and_native_tools();
        let d = accepted_end_to_end("byte_match_fallback", &[]);
        let (_p, g) = generated(d.path());
        let def = g.bundle.defs.lines().skip_while(|l| !l.contains("sf_byte")).collect::<Vec<_>>().join("\n");
        // Every source arm is tested at its value, in order...
        for v in [0, 1, 128, 254, 255] {
            assert!(def.contains(&format!("x0_x = ({v} : Int)")), "arm {v}: {def}");
        }
        assert_eq!(def.matches("x0_x = (").count(), 256, "{def}");
        // ...and the chain ends with the raw-carrier default of `Int`, after the last arm.
        let last = def.rfind("x0_x = (255 : Int)").unwrap();
        assert!(def[last..].contains("else (0 : Int)"), "no raw-carrier fallback after the last arm: {}", &def[last..]);
    }
}
