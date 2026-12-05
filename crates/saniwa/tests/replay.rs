//! Real pinned-frontend and kernel conformance fixtures. The fallback fixture compiler
//! accepts only the finite, authored test case enum, never a caller-supplied script.
mod common;

use makoto_base::{digest, DigestKind};
use saniwa::evidence::{Decl, EvidenceGoal, Expr, Level, Name};
use saniwa::{check, produce, Base, Evidence, GeneratedGoals, Toolchain, Verdict};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

const DEFS: &str = "import Makoto.Prelude\nimport Makoto.Proof.Termination\n\nnamespace MakotoPkg\nnoncomputable section\n\nend\nend MakotoPkg\n";

const GOALS: &[&str] = &[
    "∀ (x : Int), 0 < x → 0 ≤ x + x",
    "∀ (x : Nat), (x + 0, true).1 = x",
    "(7 : Nat) < 19",
    "∀ (o : Option Nat), o = o",
    "True",
    "False",
    "(List.replicate 1000000 ()).length = 1000000",
];

fn goal_id(n: usize) -> String {
    format!("main::fixture#s{n}.assert.1")
}

fn goals_text(stmts: &[&str]) -> String {
    let mut s = "import MakotoPkg.Defs\n\nnamespace MakotoPkg.Goals\n\n".to_string();
    for (i, stmt) in stmts.iter().enumerate() {
        s.push_str(&format!("def G{} : Prop :=\n  {stmt}\n\n", i + 1));
    }
    s.push_str("end MakotoPkg.Goals\n");
    s
}

struct Scratch(PathBuf);

impl Scratch {
    fn new() -> Self {
        static COUNTER: AtomicUsize = AtomicUsize::new(0);
        loop {
            let dir = std::env::temp_dir().join(format!(
                "saniwa-conformance-{}-{}",
                std::process::id(),
                COUNTER.fetch_add(1, Ordering::Relaxed),
            ));
            match fs::create_dir(&dir) {
                Ok(()) => return Self(dir.canonicalize().unwrap()),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => panic!("fixture directory: {e}"),
            }
        }
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn build(dir: &Path, stmts: &[&str]) -> Base {
    let ids = (1..=stmts.len()).map(goal_id).collect::<Vec<_>>();
    Base::build_generated(
        dir,
        DEFS,
        GeneratedGoals {
            text: &goals_text(stmts),
            ids: &ids,
        },
    )
    .expect("generate and audit fixture base")
}

#[derive(Copy, Clone, Debug)]
enum Case {
    Omega,
    Simp,
    Decide,
    DecideKernel,
    Match,
    UnusedDeclaration,
}

impl Case {
    fn ordinal(self) -> usize {
        match self {
            Self::Omega => 1,
            Self::Simp => 2,
            Self::Decide | Self::DecideKernel => 3,
            Self::Match => 4,
            Self::UnusedDeclaration => 5,
        }
    }

    fn script(self) -> &'static str {
        match self {
            Self::Omega => "intro x h\nomega",
            Self::Simp => "intro x\nsimp",
            Self::Decide => "decide",
            Self::DecideKernel => "decide +kernel",
            // A dependent motive ensures the elaborator leaves a structural eliminator.
            Self::Match => "intro o\nexact match o with\n| none => rfl\n| some _ => rfl",
            // Add a legitimate private-to-production theorem with the public checked API.
            // It is deliberately unused, and cannot appear in evidence or be seen by replay.
            Self::UnusedDeclaration => "run_tac Lean.addDecl (.thmDecl { name := `ProducerOnly, levelParams := [], type := Lean.mkConst `True, value := Lean.mkConst `True.intro })\ntrivial",
        }
    }
}

fn fixture_frontend(base: &Base, dir: &Path) -> std::process::Output {
    let tc = base.toolchain();
    Command::new(tc.frontend())
        .current_dir(dir)
        .env_clear()
        .arg(tc.kernel_lib())
        .arg(tc.proof_lib())
        .arg(base.directory())
        .args(["Wrapper", "Wrapper.lean", "Wrapper.olean"])
        .output()
        .unwrap()
}

fn silent_diagnostic(base: &Base) {
    let tmp = Scratch::new();
    let wrapper = r#"import Makoto.Proof.Auto
import MakotoPkg.Defs
import MakotoPkg.Goals
theorem MakotoEvidence.ev : MakotoPkg.Goals.G5 := by
  unfold MakotoPkg.Goals.G5
  run_tac Lean.logAt (← Lean.getRef) "quiet message" .information true
  trivial
"#;
    fs::write(tmp.0.join("Wrapper.lean"), wrapper).unwrap();
    // Control: the stock command succeeds and omits the deliberately silent
    // message. An empty stdout/stderr check would let this wrapper through.
    let tc = base.toolchain();
    let ordinary = Command::new(tc.lean())
        .current_dir(&tmp.0)
        .env_clear()
        .env(
            "LEAN_PATH",
            std::env::join_paths([tc.kernel_lib(), tc.proof_lib(), base.directory()]).unwrap(),
        )
        .args(["-j1", "-DElab.async=false", "Wrapper.lean"])
        .output()
        .unwrap();
    assert!(
        ordinary.status.success() && ordinary.stdout.is_empty() && ordinary.stderr.is_empty(),
        "silent diagnostic control failed: {ordinary:?}"
    );
    let checked = fixture_frontend(base, &tmp.0);
    assert_eq!(checked.status.code(), Some(1));
    assert!(!tmp.0.join("Wrapper.olean").exists());

    fs::write(
        tmp.0.join("Wrapper.lean"),
        wrapper.replace("  trivial", "  skip").replace(
            "  run_tac Lean.logAt (← Lean.getRef) \"quiet message\" .information true\n",
            "",
        ),
    )
    .unwrap();
    let open = fixture_frontend(base, &tmp.0);
    assert_eq!(open.status.code(), Some(1));
    let residue = String::from_utf8(open.stderr).unwrap();
    assert!(
        residue.contains("Tactic.unsolvedGoals") && residue.contains("True"),
        "{residue}"
    );
}

// The stock elaborator may add a new declaration. An assumption introduced
// this way is expressible in the producer environment, but has no A2 encoding.
fn refuse_producer_assumption(base: &Base) {
    let tmp = Scratch::new();
    let src = r#"import Makoto.Proof.Auto
import MakotoPkg.Defs
import MakotoPkg.Goals
theorem MakotoEvidence.ev : MakotoPkg.Goals.G6 := by
  unfold MakotoPkg.Goals.G6
  run_tac Lean.addDecl (.axiomDecl { name := `ProducerOnly, levelParams := [], type := Lean.mkConst `False, isUnsafe := false })
  exact ProducerOnly
"#;
    fs::write(tmp.0.join("Wrapper.lean"), src).unwrap();
    let compiled = fixture_frontend(base, &tmp.0);
    assert!(
        compiled.status.success(),
        "test assumption failed to elaborate: {compiled:?}"
    );
    let tc = base.toolchain();
    let id = goal_id(6);
    let path = tmp.0.join("evidence");
    let refused = Command::new(tc.exporter())
        .env_clear()
        .current_dir(&tmp.0)
        .arg(tc.kernel_lib())
        .arg(tc.proof_lib())
        .arg(base.directory())
        .arg(tmp.0.join("Wrapper.olean"))
        .arg(&path)
        .arg(base.digest().to_string())
        .arg(&id)
        .arg(base.goal_digest(&id).unwrap().to_string())
        .arg("6")
        .output()
        .unwrap();
    assert_eq!(refused.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&refused.stderr).contains("declaration kind is not supported"));
    assert!(!path.exists());
}

// Pinned, fixed inputs for a host (such as a nested Seatbelt test runner) that
// disallows setting up a new sandbox. No untrusted inputs can reach this entry point.
fn export_fixture(base: &Base, case: Case) -> Evidence {
    let tmp = Scratch::new();
    let tc = base.toolchain();
    let n = case.ordinal();
    let id = goal_id(n);
    let script = case
        .script()
        .lines()
        .map(|s| format!("  {s}\n"))
        .collect::<String>();
    let wrapper = format!("import Makoto.Proof.Auto\nimport MakotoPkg.Defs\nimport MakotoPkg.Goals\ntheorem MakotoEvidence.ev : MakotoPkg.Goals.G{n} := by\n  unfold MakotoPkg.Goals.G{n}\n{script}");
    fs::write(tmp.0.join("Wrapper.lean"), wrapper).unwrap();
    let output = fixture_frontend(base, &tmp.0);
    assert!(
        output.status.success() && output.stdout.is_empty() && output.stderr.is_empty(),
        "fixed {case:?} failed: {output:?}"
    );

    let dest = tmp.0.join("ev.json");
    let output = Command::new(tc.exporter())
        .env_clear()
        .current_dir(&tmp.0)
        .arg(tc.kernel_lib())
        .arg(tc.proof_lib())
        .arg(base.directory())
        .arg(tmp.0.join("Wrapper.olean"))
        .arg(&dest)
        .arg(base.digest().to_string())
        .arg(&id)
        .arg(base.goal_digest(&id).unwrap().to_string())
        .arg(n.to_string())
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "export of {case:?} failed: {output:?}"
    );
    Evidence::decode(&fs::read(dest).unwrap()).expect("canonical export")
}

fn accepted(v: Verdict) -> Vec<String> {
    match v {
        Verdict::Accepted { axioms } => {
            assert!(axioms
                .iter()
                .all(|a| matches!(a.as_str(), "propext" | "Quot.sound" | "Classical.choice")));
            axioms
        }
        other => panic!("expected kernel acceptance: {other:?}"),
    }
}

fn rejected(v: Verdict) {
    assert!(
        matches!(v, Verdict::Rejected { .. }),
        "expected rejection: {v:?}"
    );
}

fn envelope(base: &Base, n: usize) -> EvidenceGoal {
    let id = goal_id(n);
    EvidenceGoal {
        digest: base.goal_digest(&id).unwrap(),
        id,
    }
}

fn constant(base: &Base, n: usize, parts: &[&str]) -> Evidence {
    let mut names = vec![Name::Anonymous];
    for &part in parts {
        names.push(Name::Str(names.len() as u32 - 1, part.to_string()));
    }
    let expr = Expr::Const((names.len() - 1) as u32, vec![]);
    Evidence {
        base: base.digest(),
        goal: envelope(base, n),
        names,
        levels: vec![],
        exprs: vec![expr],
        decls: vec![],
        proof: 0,
    }
}

fn hostile_evidence(base: &Base) {
    // The caller selects G6 = False. A perfectly bound envelope cannot turn
    // a True proof (or a Prop-valued expression) into its inhabitant.
    for parts in [
        &["True", "intro"][..],
        &["MakotoPkg", "Goals", "G6"],
        &["sorryAx"],
        &["Lean", "reduceBool"],
        &["Lean", "reduceNat"],
        &["Lean", "ofReduceBool"],
        &["Lean", "ofReduceNat"],
        &["Lean", "trustCompiler"],
        &["ProducerOnly"],
    ] {
        rejected(check(base, &goal_id(6), &constant(base, 6, parts)));
    }

    // Non-polymorphic True.intro applied to a well-scoped universe argument.
    let mut e = constant(base, 5, &["True", "intro"]);
    e.levels.push(Level::Zero);
    e.exprs = vec![Expr::Const(2, vec![0])];
    rejected(check(base, &goal_id(5), &e));

    let good = constant(base, 5, &["True", "intro"]);
    let mut wrong = good.clone();
    wrong.goal.id = goal_id(6);
    rejected(check(base, &goal_id(5), &wrong));
    wrong = good.clone();
    wrong.goal.digest = digest(DigestKind::Goal, b"other");
    rejected(check(base, &goal_id(5), &wrong));
    wrong = good.clone();
    wrong.base = digest(DigestKind::Base, b"other");
    rejected(check(base, &goal_id(5), &wrong));
    accepted(check(base, &goal_id(5), &good));
}

fn budget_vector(base: &Base) -> Evidence {
    // All 16,384 auxiliaries are reachable. The very first comparison is
    // definitionally true, but reducing a million-cell list costs more than
    // floor(2,000,000,000 / 16,385) interrupt checks. The later declarations
    // share that first type and link to their immediate predecessor.
    let mut e = constant(base, 7, &["MakotoPkg", "Goals", "G7"]);
    e.names.extend([
        Name::Str(0, "Eq".into()),
        Name::Str(4, "refl".into()),
        Name::Str(0, "Nat".into()),
    ]);
    e.levels = vec![Level::Zero, Level::Succ(0)];
    e.exprs.extend([
        Expr::Const(5, vec![1]),
        Expr::Const(6, vec![]),
        Expr::App(1, 2),
        Expr::Nat("1000000".into()),
        Expr::App(3, 4),
    ]);
    for k in 0..16_384 {
        e.decls.push(Decl {
            ty: 0,
            val: (e.exprs.len() - 1) as u32,
            lp: vec![],
            hint: None,
        });
        e.exprs.push(Expr::Aux(k, vec![]));
    }
    e.proof = (e.exprs.len() - 1) as u32;
    e
}

#[test]
fn pinned_lean_production_and_hostile_replay() {
    if let Err(diags) = Toolchain::locate() {
        if diags.iter().all(|d| d.code == "W0001") {
            eprintln!("SKIP pinned Lean 4.30.0 is absent");
            return;
        }
        panic!("failed to provision installed Lean: {diags:?}");
    }
    let tmp = Scratch::new();
    let base = build(&tmp.0, GOALS);
    // Synthetic base-dependency graphs exercise recursor-rule, constructor-field
    // and theorem-body paths that the generated-base audit itself would refuse.
    let formal = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../formal/saniwa")
        .canonicalize()
        .unwrap();
    let support = formal.join(".lake/build/lib/lean");
    let tc = base.toolchain();
    let screen = Command::new(tc.lean())
        .env_clear()
        .current_dir(&formal)
        .env(
            "LEAN_PATH",
            std::env::join_paths([tc.kernel_lib(), support.as_path()]).unwrap(),
        )
        .args(["--run", "ScreenTest.lean"])
        .arg(tc.kernel_lib())
        .arg(&support)
        .output()
        .unwrap();
    assert!(
        screen.status.success(),
        "transitive screen conformance: {screen:?}"
    );
    silent_diagnostic(&base);
    refuse_producer_assumption(&base);
    // Only an independent host probe may excuse the sandboxed producer. When this host can
    // start a sandbox, any production failure here, W0005 included, is a defect.
    let sandbox_available = common::host_sandbox_available();
    let first = produce(&base, &goal_id(1), Case::Omega.script());
    match first {
        Ok(_) if sandbox_available => (),
        Err(ref err) if !sandbox_available && err.diagnostic().code == "W0005" => {
            eprintln!(
                "SKIP sandbox-only checks: {}. Running fixed compiler/exporter fixtures.",
                err.diagnostic().message
            );
        }
        ref other => panic!("sandboxed omega fixture: {other:?}"),
    }
    // `produce` returns the audited axiom set of the replay it ran before returning, which
    // is what a fresh `check` of the returned evidence reports.
    let produced = |n: usize, p: saniwa::Produced| {
        assert_eq!(
            p.axioms,
            accepted(check(&base, &goal_id(n), &p.evidence)),
            "produce must report its replay's axioms"
        );
        p.evidence
    };
    let make = |case: Case| {
        if sandbox_available {
            produced(
                case.ordinal(),
                produce(&base, &goal_id(case.ordinal()), case.script()).unwrap(),
            )
        } else {
            export_fixture(&base, case)
        }
    };
    let omega = if let Ok(p) = first {
        produced(1, p)
    } else {
        make(Case::Omega)
    };
    let axioms = accepted(check(&base, &goal_id(1), &omega));
    let repeated = make(Case::Omega);
    assert_eq!(
        omega.encode().unwrap(),
        repeated.encode().unwrap(),
        "repeat producer bytes"
    );
    assert_eq!(axioms, accepted(check(&base, &goal_id(1), &repeated)));
    assert!(!omega.decls.is_empty(), "expected generated omega helper");

    for case in [
        Case::Simp,
        Case::Decide,
        Case::DecideKernel,
        Case::Match,
        Case::UnusedDeclaration,
    ] {
        let e = make(case);
        let axioms = accepted(check(&base, &goal_id(case.ordinal()), &e));
        if matches!(case, Case::Decide | Case::DecideKernel) {
            assert!(axioms.is_empty());
        }
        if matches!(case, Case::DecideKernel) {
            assert!(
                !e.decls.is_empty(),
                "kernel decision auxiliary was not exercised"
            );
        }
        if matches!(case, Case::UnusedDeclaration) {
            assert!(e.decls.is_empty());
        }
    }
    if sandbox_available {
        // Even explicitly adding an assumption to the producer environment using
        // its checked API leaves no admissible proof of the selected False goal.
        let injected = "run_tac Lean.addDecl (.axiomDecl { name := `ProducerOnly, levelParams := [], type := Lean.mkConst `False, isUnsafe := false })\nexact ProducerOnly";
        for (n, script) in [
            (6, injected),
            (6, "sorry"),
            (3, "native_decide"),
            (6, "skip"),
        ] {
            let err =
                produce(&base, &goal_id(n), script).expect_err("hostile or incomplete production");
            assert_ne!(err.diagnostic().code, "W0005");
        }
    }
    hostile_evidence(&base);

    // Exercise the distributed CLI on the sealed base. A noncanonical object
    // must stop at the wire boundary, before the base needs to be opened.
    let evidence_path = tmp.0.join("object.json");
    let mut bytes = omega.encode().unwrap();
    for (code, expected) in [(0, "accepted"), (1, "rejected")] {
        fs::write(&evidence_path, &bytes).unwrap();
        let result = Command::new(env!("CARGO_BIN_EXE_saniwa"))
            .arg("check")
            .arg(base.directory())
            .arg(goal_id(1))
            .arg(&evidence_path)
            .output()
            .unwrap();
        assert_eq!(result.status.code(), Some(code), "{result:?}");
        let verdict: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
        assert_eq!(verdict["verdict"], expected);
        if code == 1 {
            assert_eq!(verdict["code"], "W0100");
        }
        bytes.push(b'\n');
    }

    let mut changed = GOALS.to_vec();
    changed[5] = "True";
    let other_base = build(&tmp.0, &changed);
    assert_eq!(
        base.goal_digest(&goal_id(1)),
        other_base.goal_digest(&goal_id(1))
    );
    assert_ne!(base.digest(), other_base.digest());
    rejected(check(&other_base, &goal_id(1), &omega));

    let result = check(&base, &goal_id(7), &budget_vector(&base));
    let Verdict::Inconclusive { reason } = result else {
        panic!("expected per-admission resource exhaustion, got {result:?}");
    };
    assert_eq!(reason.message, "kernel interrupt-check ceiling exhausted");
}
