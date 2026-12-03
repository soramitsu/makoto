//! Regeneration and artifact provenance are tested separately from proof production.
use makoto_base::{digest, to_canonical, DigestKind};
use saniwa::evidence::{EvidenceGoal, Expr, Name};
use saniwa::{check, Base, Evidence, Toolchain, Verdict};
use serde_json::json;
use sha2::Digest as _;
use std::{fs, path::PathBuf};

const DEFS: &str = "import Makoto.Prelude\nimport Makoto.Proof.Termination\n\nnamespace MakotoPkg\nnoncomputable section\n\ndef m_main.sf_ignore (x0_arg : Int) : Int :=\n  (0 : Int)\n\nend\nend MakotoPkg\n";
const GOALS: &str = "import MakotoPkg.Defs\n\nnamespace MakotoPkg.Goals\n\ndef G1 : Prop :=\n  True\n\ndef G2 : Prop :=\n  True\n\nend MakotoPkg.Goals\n";
struct Dir(PathBuf);
impl Drop for Dir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn regenerated_goal_identities_and_authenticated_artifacts() {
    let tc = match Toolchain::locate() {
        Ok(tc) => tc,
        Err(ds) if ds.iter().all(|d| d.code == "W0001") => {
            eprintln!("SKIP: pinned Lean 4.30.0 is absent");
            return;
        }
        Err(ds) => panic!("toolchain provisioning: {ds:?}"),
    };
    let p = std::env::temp_dir().join(format!("saniwa-base-test-{}", std::process::id()));
    fs::create_dir(&p).unwrap();
    let work = Dir(p);
    let ids = ["main::f#s0.assert.1", "main::g#s1.assert.1"];
    fs::write(
        work.0.join("goal-ids.json"),
        to_canonical(&json!(ids)).unwrap(),
    )
    .unwrap();
    let base = Base::build(&work.0, DEFS, GOALS).unwrap();
    let rebuilt = Base::build(&work.0, DEFS, GOALS).unwrap();
    assert_eq!(
        fs::read(base.directory().join("base.json")).unwrap(),
        fs::read(rebuilt.directory().join("base.json")).unwrap()
    );
    let expected = to_canonical(
        &json!({"rules":1,"definitions":digest(DigestKind::Definitions,DEFS.as_bytes()),
        "prelude":tc.prelude_digest(),"statement":"True"}),
    )
    .unwrap();
    assert_eq!(
        base.goals(),
        &ids.map(|id| (id.to_owned(), digest(DigestKind::Goal, expected.as_bytes())))
    );
    let expected_base = to_canonical(&json!({"kernel":tc.kernel_digest(),"prelude":tc.prelude_digest(),
        "definitions":base.definitions_digest(),"goals":base.goals(),"support":[["Makoto.Proof.Termination",digest(DigestKind::Source,
        include_bytes!("../../../formal/lean/Makoto/Proof/Termination.lean"))]]})).unwrap();
    assert_eq!(
        base.digest(),
        digest(DigestKind::Base, expected_base.as_bytes())
    );
    let mut ev = Evidence::decode(include_bytes!("wire/true-intro.json")).unwrap();
    ev.base = base.digest();
    ev.goal.id = ids[0].into();
    ev.goal.digest = base.goals()[0].1;
    let pkg = base.directory().join("MakotoPkg");
    // Extra files in the verifier's exported directory never enter the live search path.
    fs::write(pkg.join("Goals.olean.private"), b"extra publisher data").unwrap();
    assert!(matches!(
        check(&base, ids[0], &ev),
        Verdict::Accepted { .. }
    ));
    let reopened = Base::open(base.directory()).unwrap();
    fs::write(pkg.join("Goals.olean"), b"changed").unwrap();
    let Verdict::Rejected { reason } = check(&reopened, ids[0], &ev) else {
        panic!("altered module was not rejected")
    };
    assert_eq!(reason.code, "W0003");
    fs::write(base.directory().join("base.json"), b"{}").unwrap();
    assert!(Base::open(base.directory()).is_err());
    let wrong_import = DEFS.replace(
        "import Makoto.Proof.Termination",
        "import Makoto.Proof.Auto",
    );
    assert!(Base::build(&work.0, &wrong_import, GOALS).is_err());
    // A rejected module says why: the frontend's messages, positioned in the generated
    // module (a relative name, no host path), are the diagnostic's notes.
    let rejected = |defs: &str| {
        let ds = Base::build(&work.0, defs, GOALS).unwrap_err().into_vec();
        assert_eq!(ds.len(), 1, "{ds:?}");
        assert_eq!(ds[0].code, "W0003", "{ds:?}");
        assert!(
            ds[0].message.contains("MakotoPkg.Defs did not elaborate"),
            "{ds:?}"
        );
        ds[0].notes.clone()
    };
    let warning = DEFS.replace("  (0 : Int)", "  sorry");
    let notes = rejected(&warning);
    assert!(
        notes.len() == 1
            && notes[0].starts_with("MakotoPkg/Defs.lean:7:")
            && notes[0].contains(": warning: declaration uses"),
        "{notes:?}"
    );
    // DEFS itself leaves x0_arg unused: that linter is off. `autoImplicit := false` is
    // on, so an auto-bound type variable is an error and the package is rejected.
    let implicit = DEFS.replace("(x0_arg : Int)", "(x0_arg : α)");
    let notes = rejected(&implicit);
    assert!(
        notes.iter().any(|n| n.starts_with("MakotoPkg/Defs.lean:7:")
            && n.contains(": error: ")
            && n.contains('α')),
        "{notes:?}"
    );
    assert!(notes
        .iter()
        .all(|n| !n.contains(&*work.0.to_string_lossy())));
    let mistake = GOALS.replace("  True", "  0");
    assert!(Base::build(&work.0, DEFS, &mistake).is_err());
}

#[test]
fn packed_recursive_arguments_generate_a_private_matcher_helper() {
    if let Err(ds) = Toolchain::locate() {
        if ds.iter().all(|d| d.code == "W0001") {
            eprintln!("SKIP pinned Lean 4.30.0 is absent");
            return;
        }
        panic!("toolchain provisioning: {ds:?}");
    }
    let defs = r#"import Makoto.Prelude
import Makoto.Proof.Termination

namespace MakotoPkg
noncomputable section

def m_rank.sf_countdown (x0_i : Int) (x0_j : Int) : Int :=
  if g0 : ((0 : Int) ≤ x0_i) ∧ ((0 : Int) ≤ x0_j) then (if c1 : (0 : Int) < x0_j then (MakotoPkg.m_rank.sf_countdown (x0_i + (0 : Int)) (x0_j - (1 : Int))) else (if c2 : (0 : Int) < x0_i then (MakotoPkg.m_rank.sf_countdown (x0_i - (1 : Int)) (3 : Int)) else (1 : Int))) else (0 : Int)
termination_by ((x0_i + (1 : Int)).toNat, (x0_j + (1 : Int)).toNat)
decreasing_by makoto_decreasing

end
end MakotoPkg
"#;
    let goals = "import MakotoPkg.Defs\n\nnamespace MakotoPkg.Goals\n\ndef G1 : Prop :=\n  (MakotoPkg.m_rank.sf_countdown (0 : Int) (0 : Int)) = (1 : Int)\n\nend MakotoPkg.Goals\n";
    let p = std::env::temp_dir().join(format!("saniwa-packed-recursion-{}", std::process::id()));
    fs::create_dir(&p).unwrap();
    let work = Dir(p);
    let id = "main::countdown#d.refinement.1";
    let base = Base::build_generated(
        &work.0,
        defs,
        saniwa::GeneratedGoals {
            text: goals,
            ids: &[id.to_owned()],
        },
    )
    .expect("audit packed well-founded recursion and its equation helper");

    // The compiler's companion `_unsafe_rec` has `ConstantInfo.isPartial`. The pre-admission
    // screen (A2 §6 step 4) refuses a reference to it before the kernel sees anything. The
    // safe definition itself passes the screen and is then refused by the kernel, because
    // it is not a proof of G1.
    let reference = |parts: &[&str]| {
        let mut names = vec![Name::Anonymous];
        for &part in parts {
            names.push(Name::Str(names.len() as u32 - 1, part.to_string()));
        }
        Evidence {
            base: base.digest(),
            goal: EvidenceGoal {
                id: id.to_owned(),
                digest: base.goal_digest(id).unwrap(),
            },
            exprs: vec![Expr::Const(names.len() as u32 - 1, vec![])],
            names,
            levels: vec![],
            decls: vec![],
            proof: 0,
        }
    };
    let function = ["MakotoPkg", "m_rank", "sf_countdown"];
    let companion = [&function[..], &["_unsafe_rec"]].concat();
    for (parts, expected) in [
        (
            &companion[..],
            "non-safe or non-total declaration in base dependency closure",
        ),
        (&function[..], "kernel refused declaration"),
    ] {
        match check(&base, id, &reference(parts)) {
            Verdict::Rejected { reason } => assert_eq!(reason.message, expected, "{parts:?}"),
            other => panic!("{parts:?}: {other:?}"),
        }
    }
}

/// A1 §9: the kernel build digest is the tool-domain digest of the path-sorted
/// [relative path, SHA-256] inventory of the installed bin, include, lib and share, not
/// the release-archive checksum. Recomputed here independently of the toolchain module.
#[test]
fn kernel_identity_is_the_installed_file_inventory() {
    let tc = match Toolchain::locate() {
        Ok(tc) => tc,
        Err(ds) if ds.iter().all(|d| d.code == "W0001") => {
            eprintln!("SKIP: pinned Lean 4.30.0 is absent");
            return;
        }
        Err(ds) => panic!("toolchain provisioning: {ds:?}"),
    };
    let elan = std::env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(std::env::var_os("HOME").unwrap()).join(".elan"));
    let root = elan
        .join("toolchains/leanprover--lean4---v4.30.0")
        .canonicalize()
        .unwrap();
    let mut files = Vec::new();
    let mut dirs = ["bin", "include", "lib", "share"]
        .map(|d| root.join(d))
        .to_vec();
    while let Some(dir) = dirs.pop() {
        for entry in fs::read_dir(dir).unwrap() {
            let entry = entry.unwrap();
            if entry.file_type().unwrap().is_dir() {
                dirs.push(entry.path());
            } else {
                files.push(entry.path());
            }
        }
    }
    let lanes = 8;
    let mut records: Vec<(String, String)> = std::thread::scope(|scope| {
        let tasks = (0..lanes)
            .map(|lane| {
                let (files, root) = (&files, &root);
                scope.spawn(move || {
                    files
                        .iter()
                        .skip(lane)
                        .step_by(lanes)
                        .map(|path| {
                            let mut hash = sha2::Sha256::new();
                            std::io::copy(&mut fs::File::open(path).unwrap(), &mut hash).unwrap();
                            let name = path.strip_prefix(root).unwrap().to_str().unwrap();
                            (name.to_owned(), format!("{:x}", hash.finalize()))
                        })
                        .collect::<Vec<_>>()
                })
            })
            .collect::<Vec<_>>();
        tasks.into_iter().flat_map(|t| t.join().unwrap()).collect()
    });
    records.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
    let preimage = to_canonical(&json!(records)).unwrap();
    assert_eq!(
        tc.kernel_digest(),
        digest(DigestKind::Tool, preimage.as_bytes())
    );
    assert_ne!(tc.kernel_digest().to_hex(), tc.release_archive_sha256());
}

#[test]
fn cli_refuses_an_unapproved_kernel_installation_before_execution() {
    let p = std::env::temp_dir().join(format!("saniwa-invalid-pin-{}", std::process::id()));
    fs::create_dir(&p).unwrap();
    let work = Dir(p);
    let sysroot = work.0.join("toolchains/leanprover--lean4---v4.30.0");
    for subdir in ["bin", "lib", "include", "share"] {
        fs::create_dir_all(sysroot.join(subdir)).unwrap();
    }
    let evidence = work.0.join("evidence");
    fs::write(&evidence, include_bytes!("wire/true-intro.json")).unwrap();
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_saniwa"))
        .env("ELAN_HOME", &work.0)
        .arg("check")
        .arg(&work.0)
        .arg("main::f#s0.assert.1")
        .arg(&evidence)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1));
    let json: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(json["verdict"], "rejected");
    assert_eq!(json["code"], "W0011");
}

#[test]
fn the_complete_byte_match_fits_the_fixed_frontend_budget() {
    if let Err(ds) = Toolchain::locate() {
        if ds.iter().all(|d| d.code == "W0001") {
            eprintln!("SKIP: pinned Lean 4.30.0 is absent");
            return;
        }
        panic!("toolchain provisioning: {ds:?}");
    }
    let mut rhs = "(0 : Int)".to_string();
    for value in (0..=255).rev() {
        rhs = format!("if x0_byte = ({value} : Int) then ({value} : Int) else ({rhs})");
    }
    let defs = format!("import Makoto.Prelude\nimport Makoto.Proof.Termination\n\nnamespace MakotoPkg\nnoncomputable section\n\ndef m_main.sf_byte (x0_byte : Int) : Int :=\n  {rhs}\n\nend\nend MakotoPkg\n");
    let goals = "import MakotoPkg.Defs\n\nnamespace MakotoPkg.Goals\n\nend MakotoPkg.Goals\n";
    let dir = std::env::temp_dir().join(format!("saniwa-byte-match-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let work = Dir(dir);
    Base::build_generated(
        &work.0,
        &defs,
        saniwa::GeneratedGoals {
            text: goals,
            ids: &[],
        },
    )
    .unwrap();
}

#[test]
fn proof_edits_reuse_only_authenticated_elaboration() {
    match Toolchain::locate() {
        Ok(_) => (),
        Err(ds) if ds.iter().all(|d| d.code == "W0001") => return,
        Err(ds) => panic!("toolchain provisioning: {ds:?}"),
    }
    let work = Dir(std::env::temp_dir().join(format!("saniwa-reuse-{}", std::process::id())));
    fs::create_dir(&work.0).unwrap();
    let ids = [
        "main::f#s0.assert.1".to_owned(),
        "main::g#s1.assert.1".to_owned(),
    ];
    let goals = || saniwa::GeneratedGoals {
        text: GOALS,
        ids: &ids,
    };
    let cold = Base::build_generated_cached(&work.0, DEFS, goals()).unwrap();
    let cache = fs::read_dir(&work.0)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .find(|p| {
            p.file_name()
                .unwrap()
                .to_string_lossy()
                .starts_with("audited-")
        })
        .unwrap();
    let module = "MakotoPkg/Goals.olean";
    let original = fs::read(cold.directory().join(module)).unwrap();
    fs::write(cache.join("MakotoPkg/Unexpected.olean"), b"unlisted").unwrap();
    let warm = Base::build_generated_cached(&work.0, DEFS, goals()).unwrap();
    assert_eq!(warm.digest(), cold.digest());
    assert_ne!(warm.directory(), cold.directory());
    assert!(!warm.directory().join("expected.json").exists());
    assert!(!warm.directory().join("MakotoPkg/Unexpected.olean").exists());
    assert_eq!(
        Base::open(warm.directory()).unwrap().digest(),
        cold.digest()
    );

    let mut corrupt = original.clone();
    corrupt[0] ^= 1;
    fs::write(cache.join(module), corrupt).unwrap();
    assert_eq!(fs::read(warm.directory().join(module)).unwrap(), original);
    let repaired = Base::build_generated_cached(&work.0, DEFS, goals()).unwrap();
    assert_eq!(
        fs::read(repaired.directory().join(module)).unwrap(),
        original
    );
    assert!(repaired.directory().join("expected.json").is_file());

    let changed = GOALS.replacen("True", "False", 1);
    let other = Base::build_generated_cached(
        &work.0,
        DEFS,
        saniwa::GeneratedGoals {
            text: &changed,
            ids: &ids,
        },
    )
    .unwrap();
    assert_ne!(other.digest(), cold.digest());
}
