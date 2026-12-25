//! Soundness tests that run Lean (skipped, with a message, when `lean` or the built
//! `formal/lean` library is unavailable): the generated `Defs`/`Goals` elaborate under the
//! fixed frontend options with no diagnostic at all; representative goals of true programs
//! are proved; and for each mutant the corresponding goal is refuted by a Lean proof of its
//! negation (a counter-model), so no evidence for it can exist.

mod common;

use common::*;
use makoto_core::Program;
use std::path::{Path, PathBuf};
use std::process::Command;
use ukehi::*;

struct Lean {
    exe: PathBuf,
    lib: PathBuf,
    auto: bool,
}

fn lean() -> Option<Lean> {
    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let lib = repo.join("formal/lean/.lake/build/lib/lean");
    if !lib.join("Makoto/Prelude.olean").exists() || !lib.join("Makoto/Proof/Termination.olean").exists() {
        eprintln!("skipping Lean tests: formal/lean is not built (run `cd formal/lean && lake build`)");
        return None;
    }
    let mut candidates = vec![PathBuf::from("lean")];
    if let Some(home) = std::env::var_os("HOME") {
        candidates.push(PathBuf::from(home).join(".elan/bin/lean"));
    }
    for exe in candidates {
        if Command::new(&exe).arg("--version").output().is_ok_and(|o| o.status.success()) {
            let auto = lib.join("Makoto/Proof/Auto.olean").exists();
            return Some(Lean { exe, lib, auto });
        }
    }
    eprintln!("skipping Lean tests: `lean` is not on PATH");
    None
}

impl Lean {
    fn run(&self, dir: &Path, args: &[&str]) -> (bool, String) {
        let path = format!("{}:{}", self.lib.display(), dir.display());
        let out = Command::new(&self.exe)
            .current_dir(dir)
            .env("LEAN_PATH", path)
            .args(LEAN_OPTIONS)
            .args(args)
            .output()
            .expect("lean runs");
        let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        (out.status.success(), text)
    }

    /// Write and compile `MakotoPkg/Defs.lean` and `MakotoPkg/Goals.lean`; any diagnostic is
    /// a failure (A1 §1).
    fn package(&self, name: &str, b: &LeanBundle) -> Result<PathBuf, String> {
        // Two tests may use the same program at once.
        let test = std::thread::current().name().unwrap_or("main").to_owned();
        let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("ukehi-lean").join(test).join(name);
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("MakotoPkg")).unwrap();
        std::fs::write(dir.join("MakotoPkg/Defs.lean"), &b.defs).unwrap();
        std::fs::write(dir.join("MakotoPkg/Goals.lean"), &b.goals).unwrap();
        for m in ["Defs", "Goals"] {
            let src = format!("MakotoPkg/{m}.lean");
            let out = format!("MakotoPkg/{m}.olean");
            let (ok, text) = self.run(&dir, &["-R", ".", "-o", &out, &src]);
            if !ok || !text.trim().is_empty() {
                return Err(format!("{name}: {src} did not elaborate cleanly:\n{text}"));
            }
        }
        Ok(dir)
    }

    /// Elaborate a file of proofs against a compiled package.
    fn check(&self, dir: &Path, file: &str, text: &str) -> (bool, String) {
        std::fs::write(dir.join(file), text).unwrap();
        let (ok, out) = self.run(dir, &[file]);
        (ok && !out.contains("error"), out)
    }
}

fn bundle(p: &Program) -> (Obligations, LeanBundle) {
    let obs = enumerate(p).unwrap_or_else(|d| panic!("{d:#?}"));
    let b = emit(p, &obs).unwrap_or_else(|d| panic!("{d:#?}"));
    (obs, b)
}

fn number(b: &LeanBundle, id: &str) -> usize {
    b.goal(id).unwrap_or_else(|| panic!("no goal {id}")).number
}

/// A theorem proving goal `n` with a script (A1 §8.7 shape).
fn prove(n: usize, script: &str) -> String {
    let mut s = format!("theorem proof_G{n} : MakotoPkg.Goals.G{n} := by\n  unfold MakotoPkg.Goals.G{n}\n");
    for l in script.lines() {
        s.push_str("  ");
        s.push_str(l);
        s.push('\n');
    }
    s
}

/// The tactics used to discharge the instantiated hypotheses of a counter-model (`cm`) and
/// to refute its instantiated claim (`cm_claim`). Test-only, untrusted.
const CM: &str = r#"
syntax "cm" : tactic
macro_rules
  | `(tactic| cm) => `(tactic| first
    | decide
    | (constructor <;> cm)
    | (intro w a b; simp only [Makoto.Seq.len, List.length_cons, List.length_nil] at b
       first | omega | (have hw : w = 0 := by omega
                        subst hw; decide))
    | (unfold MakotoPkg.m_main.sf_sorted; intro i hi j hj
       simp only [Makoto.Seq.len, List.length_cons, List.length_nil] at hi hj
       have h1 : i = 0 := by omega
       have h2 : j = 0 := by omega
       subst h1; subst h2; decide)
    | (intro i hi; simp only [Makoto.Seq.len, List.length_cons, List.length_nil] at hi; omega)
    | (intro i hi; omega))

syntax "cm_claim" : tactic
macro_rules
  | `(tactic| cm_claim) => `(tactic| first
    | decide
    | (rintro ⟨x, h0, h1⟩; omega)
    | (intro hc; exact hc))
"#;

/// A theorem refuting goal `n`: the goal's binders instantiated at `values` (in binder
/// order), each hypothesis discharged by `cm`, and the instantiated claim refuted by `cm`.
fn refute(b: &LeanBundle, id: &str, values: &[(&str, &str)]) -> String {
    let g = b.goal(id).unwrap_or_else(|| panic!("no goal {id}"));
    let mut args = Vec::new();
    for (name, _, _) in &g.binders {
        let v = values.iter().find(|(n, _)| n == name).unwrap_or_else(|| panic!("{id}: no value for binder `{name}`")).1;
        args.push(format!("({v})"));
    }
    for _ in &g.hypotheses {
        args.push("(by cm)".into());
    }
    let n = g.number;
    format!(
        "theorem refute_G{n} : ¬ MakotoPkg.Goals.G{n} := by\n  unfold MakotoPkg.Goals.G{n}\n  intro h\n  have hc := h {}\n  revert hc\n  cm_claim\n",
        args.join(" ")
    )
}

fn proof_file(l: &Lean, body: &str) -> String {
    let import = if l.auto { "import Makoto.Proof.Auto\n" } else { "import Makoto.Proof.Seq\n" };
    format!("{import}import MakotoPkg.Goals\n{CM}\n{body}")
}

#[test]
fn generated_modules_elaborate_cleanly() {
    let Some(l) = lean() else { return };
    let mut programs: Vec<(&str, Program)> = makoto_validate::samples::all();
    programs.push(("get_or_zero", get_or_zero()));
    programs.push(("ledger_sum", ledger_sum()));
    programs.push(("search_sorted", search_sorted()));
    programs.push(("assert_pair", assert_pair()));
    programs.push(("used_recursive_let", used_recursive_let()));
    programs.push(("guarded_recursion", guarded_recursion()));
    programs.push(("keep_slice", keep_slice()));
    programs.push(("touch_slice", touch_slice()));
    for (name, p) in &programs {
        let (_, b) = bundle(p);
        l.package(name, &b).unwrap_or_else(|e| panic!("{e}"));
    }
}

#[test]
fn diverging_recursive_definitions_are_refused_twice() {
    let Some(l) = lean() else { return };
    for (name, p) in [("unused_let", unused_recursive_let()), ("wildcard_match", wildcard_match_self_call())] {
        let (obs, b) = bundle(&p);
        // Admission: Lean rejects the definition, which still contains the call `f(n)`.
        let err = l.package(name, &b).expect_err("a non-descending self-call must not be admitted");
        assert!(err.contains("Defs.lean"), "{err}");
        // Proof: the `termination` goal of `f(n)` is open — its negation is a theorem.
        let t = obs.list.iter().find(|o| o.class == Class::Termination).expect("a termination goal");
        let g = b.goal(&t.id).unwrap();
        assert!(!g.statement.contains("MakotoPkg."), "the goal is stated independently of the definition");
        let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("ukehi-lean").join(format!("{name}-goal"));
        std::fs::create_dir_all(&dir).unwrap();
        let text = format!(
            "import Makoto.Prelude\ndef G : Prop :=\n  {}\ntheorem open_goal : ¬ G := by\n  unfold G\n  intro h\n  have := h 1 (by decide)\n  omega\n",
            g.statement.replace('\n', "\n  ")
        );
        let (ok, out) = l.check(&dir, "Open.lean", &text);
        assert!(ok, "{name}: {out}");
    }
}

#[test]
fn true_programs_prove() {
    let Some(l) = lean() else { return };
    // The worked example, with explicit scripts.
    let (_, b) = bundle(&get_or_zero());
    let dir = l.package("get_or_zero_proofs", &b).unwrap();
    let mut body = String::new();
    body += &prove(1, "intro x0_a x0_i r0 h1 h2 h3 h4\nexact ⟨by omega, h4⟩");
    body += &prove(2, "intro x0_a x0_i t0_0 t1_0 h1 h2 h3 h4 h5 h6\nrw [h6] at h5\nhave h := of_decide_eq_true h5.symm\nomega");
    body += &prove(3, "intro x0_a x0_i t0_0 t1_0 t2_0 t3_0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 _\nrw [h10, h7]");
    body += &prove(4, "intro x0_a x0_i t0_0 t1_0 h1 h2 h3 h4 h5 h6 h7\nrw [h6] at h5\nhave h := of_decide_eq_false h5.symm\nomega");
    let (ok, out) = l.check(&dir, "Proofs.lean", &proof_file(&l, &body));
    assert!(ok, "{out}");

    // Binary search: midpoint bounds and overflow with explicit linear arithmetic; the
    // concrete precondition `sorted([1, 3, 5, 7, 9, 11])` by case analysis.
    let (_, b) = bundle(&makoto_validate::samples::binary_search());
    let dir = l.package("binary_search_proofs", &b).unwrap();
    let ov = number(&b, "main::binary_search#s7.overflow.1");
    let bd = number(&b, "main::binary_search#s8.bounds.1");
    let pre = number(&b, "main::main#s2.precondition.1");
    let mut body = String::new();
    body += &prove(ov, "intros\nsubst_vars\nomega");
    body += &prove(bd, "intros\nsubst_vars\nsimp only [decide_eq_true_eq] at *\nomega");
    body += &prove(
        pre,
        "intros
subst_vars
unfold MakotoPkg.m_main.sf_sorted
intro i hi j hj
simp only [Makoto.Seq.len, List.length_cons, List.length_nil] at hi hj
have hi6 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
have hj6 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
rcases hi6 with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hj6 with rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | omega",
    );
    if l.auto {
        // The portfolio, where present: invariant preservation, the loop measure, both
        // returns and the examples.
        for id in [
            "main::binary_search#s3.invariant_entry.1",
            "main::binary_search#s3.invariant_preserved.1",
            "main::binary_search#s3.invariant_preserved.2",
            "main::binary_search#s3.invariant_preserved.3",
            "main::binary_search#s3.termination.1",
            "main::binary_search#s18.postcondition.1",
            "main::binary_search#s20.postcondition.1",
            "main::@example1#d.example.3",
            "main::@example2#d.example.3",
        ] {
            body += &prove(number(&b, id), "ukehi_auto");
        }
    }
    let (ok, out) = l.check(&dir, "Proofs.lean", &proof_file(&l, &body));
    assert!(ok, "{out}");

    // `ensures forall |i in 0..a.len()| a[i] == old(a)[i]` on `&mut [u8]` is well-defined:
    // the final referent keeps its entry length.
    let (_, b) = bundle(&keep_slice());
    let dir = l.package("keep_slice", &b).unwrap();
    let mut body = prove(1, "intros\nomega");
    body += &prove(2, "intros\nomega");
    let (ok, out) = l.check(&dir, "Proofs.lean", &proof_file(&l, &body));
    assert!(ok, "{out}");

    // A loop writing through `&mut [u8]` with a postcondition on `old(a)[k]` and no length
    // invariant: the loop cut keeps the slice's length (ch. 04 §2.6 step 2), so the
    // postcondition, its definedness and the invariant's definedness at the cut are provable.
    let (_, b) = bundle(&touch_slice());
    let dir = l.package("touch_slice", &b).unwrap();
    let mut body = String::new();
    body += &prove(number(&b, "main::touch#d.spec_wf.1"), "intros\nomega");
    body += &prove(number(&b, "main::touch#d.spec_wf.2"), "intros\nomega");
    body += &prove(number(&b, "main::touch#s1.spec_wf.4"), "intros\nomega");
    body += &prove(
        number(&b, "main::touch#s1.invariant_preserved.2"),
        "intro x0_a x0_i x1_a x1_i t0_0 t1_0 t2_0 x0_x x2_a t3_0 x2_i h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 k hk
subst h18
rw [Makoto.Seq.len_update] at hk
rw [Makoto.Seq.get_update]
split
· rename_i hc
  obtain ⟨rfl, -, -⟩ := hc
  rw [h16]
  exact h8 _ hk
· exact h8 k hk",
    );
    body += &prove(number(&b, "main::touch#s9.postcondition.1"), "intros\nrename_i k hk\napply_assumption\nexact hk");
    let (ok, out) = l.check(&dir, "Proofs.lean", &proof_file(&l, &body));
    assert!(ok, "{out}");

    // Signed division truncates: `-7 / 3 == -2`.
    let (_, b) = bundle(&signed_division(-2));
    let dir = l.package("divide_true", &b).unwrap();
    let n = number(&b, "main::q#s1.postcondition.1");
    let body = prove(n, "intro t0_0 h1 h2\nrw [h1]\ndecide");
    let (ok, out) = l.check(&dir, "Proofs.lean", &proof_file(&l, &body));
    assert!(ok, "{out}");
}

#[test]
fn mutants_are_refuted() {
    let Some(l) = lean() else { return };
    let mut failures = Vec::new();
    let mut check = |name: &str, p: Program, id: &str, values: &[(&str, &str)]| {
        let (_, b) = bundle(&p);
        let dir = match l.package(name, &b) {
            Ok(d) => d,
            Err(e) => return failures.push(e),
        };
        let (ok, out) = l.check(&dir, "Refute.lean", &proof_file(&l, &refute(&b, id, values)));
        if !ok {
            failures.push(format!("{name}: could not refute {id}:\n{out}"));
        }
    };

    // `lo = mid`: on `[5]` searching for 7, the interval `[0, 1)` does not shrink.
    check(
        "bs_lo_mid",
        binary_search_lo_mid(),
        "main::binary_search#s3.termination.1",
        &[
            ("x0_data", "([(5 : Int)] : List Int)"),
            ("x0_target", "(7 : Int)"),
            ("x0_lo", "(0 : Int)"),
            ("t0_0", "(1 : Int)"),
            ("x0_hi", "(1 : Int)"),
            ("x1_lo", "(0 : Int)"),
            ("x1_hi", "(1 : Int)"),
            ("t1_0", "true"),
            ("t2_0", "(1 : Int)"),
            ("t3_0", "(0 : Int)"),
            ("x0_mid", "(0 : Int)"),
            ("t4_0", "(0 : Int)"),
            ("x0_v", "(5 : Int)"),
            ("t5_0", "true"),
            ("t6_0", "(1 : Int)"),
            ("x2_lo", "(0 : Int)"),
            ("t7_0", "false"),
            ("x2_hi", "(0 : Int)"),
            ("x3_lo", "(0 : Int)"),
            ("x3_hi", "(1 : Int)"),
        ],
    );
    // A bounds site with no precondition: the empty slice.
    check(
        "unchecked_first",
        unchecked_first(),
        "main::op#s0.bounds.1",
        &[("x0_a", "([] : List Int)")],
    );
    // `ensures false` on a unit function: the goal is `False` itself.
    check("ensures_false", implicit_return_ensures_false(), "main::never#s0.postcondition.1", &[]);
    // The head resets the measure variable: from `i = 9` the body leaves `i = 1`.
    check(
        "head_mutates",
        head_mutates_measure(),
        "main::op#s1.termination.1",
        &[
            ("x0_i", "(0 : Int)"),
            ("x1_i", "(9 : Int)"),
            ("t0_0", "true"),
            ("x2_i", "(0 : Int)"),
            ("t1_0", "(1 : Int)"),
            ("x3_i", "(1 : Int)"),
        ],
    );
    // The callee's `ensures false` is not available to the descent of its own call.
    check(
        "post_descent",
        post_used_for_descent(),
        "main::f#s3.termination.1",
        &[("x0_n", "(1 : Int)"), ("t0_0", "false")],
    );
    // Writing 20 into a `&mut Small` owes `20 < 10`.
    check("refined_write", refined_write_through_mut(), "main::set#s0.refinement.1", &[("x0_x", "(5 : Int)")]);
    // `exists |x: nat| x + 1 == 0`: `-1` is not a `nat`.
    check("exists_nat", exists_nat_minus_one(), "main::op#s0.assert.1", &[]);
    // Executable `/` truncates: `-7 / 3 == -3` is false.
    check("divide_euclid", signed_division(-3), "main::q#s1.postcondition.1", &[("t0_0", "(-2 : Int)")]);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

#[test]
fn writing_a_refined_place_at_its_base_type_is_not_core() {
    // Ukehi relies on the validator for this: every change of refinement is a `Coerce`.
    assert!(makoto_validate::validate(&refined_write_without_coercion()).is_err());
    assert!(enumerate(&refined_write_without_coercion()).is_err());
}
