//! Map admission diagnostics from the generated module back to source. A generated
//! location is sufficient to test this translation without an installed Lean worker.
use super::*;
use crate::native::WorkDir;

#[test]
fn admission_notes_track_recursive_definitions_and_do_not_guess_between_goals() {
    let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
    let root = tmp.path();
    std::fs::create_dir(root.join("src")).unwrap();
    std::fs::write(
        root.join("Kamotsu.toml"),
        crate::commands::new::manifest("count"),
    )
    .unwrap();
    std::fs::write(
        root.join("src/main.mkt"),
        r#"
spec fn count(n: int) -> int
    requires n >= 0
    decreases n
{ if n == 0 { 0 } else { 1 + count(n - 1) } }
fn main() {
    assert count(0) == 0;
    assert count(1) == 1;
}
"#,
    )
    .unwrap();
    let package = crate::load(root).unwrap_or_else(|e| panic!("{}", e.diagnostics.render(&e.map)));
    let generated = generate_goals(&package).unwrap();
    let line =
        |text: &str, prefix: &str| text.lines().position(|l| l.starts_with(prefix)).unwrap() + 1;
    let n = line(&generated.bundle.defs, "def m_main.sf_count");
    let note = format!("MakotoPkg/Defs.lean:{n}:1: makoto_decreasing failed");
    let rejected = Diagnostic::error("W0003", Span::DUMMY, "MakotoPkg.Defs rejected")
        .with_note(note.clone())
        .with_note(note.clone());
    let mapped = explain_rejected_module(&generated, rejected);
    assert_eq!(mapped.span, generated.spec_fns[0].span);
    assert!(mapped.notes[0].contains("main::count"));
    let termination = generated
        .obligations
        .list
        .iter()
        .find(|o| o.class.as_str() == "termination")
        .unwrap();
    assert!(mapped.notes[0].contains(&termination.id));
    assert_eq!(&mapped.notes[1..], &[note.clone(), note]);

    let notes = |i| {
        format!(
            "MakotoPkg/Goals.lean:{}:3: rejected",
            line(&generated.bundle.goals, &format!("def G{i} :"))
        )
    };
    let first =
        Diagnostic::error("W0003", Span::DUMMY, "MakotoPkg.Goals rejected").with_note(notes(1));
    let mapped = explain_rejected_module(&generated, first.clone());
    assert_eq!(mapped.span, generated.obligations.list[0].span);
    assert!(mapped.notes[0].contains(&generated.obligations.list[0].id));
    let last = generated.obligations.list.len();
    let mixed = first.with_note(notes(last)).with_note("unrelated location");
    let mapped = explain_rejected_module(&generated, mixed);
    assert_eq!(mapped.span, Span::DUMMY);
    assert!(mapped.notes[1].contains(&generated.obligations.list[last - 1].id));
    assert_eq!(mapped.notes.last().unwrap(), "unrelated location");
}

#[test]
fn sparse_groups_keep_input_indices_and_mark_short_worker_replies_inconclusive() {
    let selected = |i: usize| i % 3 != 1;
    for jobs in [0, 1, 4, 80] {
        let results = groups(57, jobs, selected, |indices| {
            assert!(indices.len() <= saniwa::BATCH_SIZE);
            indices
                .iter()
                .map(|&i| {
                    outcome(
                        vec![i as u8],
                        true,
                        saniwa::Verdict::Accepted {
                            axioms: vec!["propext".into()],
                        },
                    )
                })
                .collect()
        });
        assert_eq!(results.len(), 57);
        for (i, result) in results.iter().enumerate() {
            if !selected(i) {
                assert!(result.is_none());
                continue;
            }
            let Some(Outcome::Accepted {
                evidence,
                digest: id,
                axioms,
                cached,
            }) = result
            else {
                panic!("{result:?}")
            };
            assert_eq!(evidence, &[i as u8]);
            assert_eq!(*id, digest(DigestKind::Evidence, evidence));
            assert!(axioms.contains("propext") && *cached);
        }
    }
    let short = groups(4, 1, selected, |_| {
        vec![outcome(
            vec![],
            false,
            saniwa::Verdict::Rejected {
                reason: Diagnostic::error("W0007", Span::DUMMY, "rejected"),
            },
        )]
    });
    assert!(matches!(
        short[0],
        Some(Outcome::Open {
            reason: OpenReason::Rejected,
            ..
        })
    ));
    assert!(short[1].is_none());
    for i in [2, 3] {
        assert!(inconclusive(short[i].as_ref()));
    }
}

#[test]
fn producer_failures_distinguish_missing_evidence_from_infrastructure() {
    for (code, expected) in [
        ("W0006", OpenReason::NoEvidence),
        ("W0007", OpenReason::Rejected),
        ("W0012", OpenReason::Inconclusive),
        ("W0005", OpenReason::Inconclusive),
    ] {
        let diagnostic = Diagnostic::error(code, Span::DUMMY, "worker stopped");
        let Outcome::Open { reason, diagnostic } = production_failure(diagnostic.into()) else {
            panic!("unexpected proof")
        };
        assert_eq!(reason, expected);
        if code == "W0005" {
            assert_eq!(diagnostic.code, codes::SANDBOX_UNAVAILABLE);
            assert!(diagnostic
                .notes
                .iter()
                .any(|s| s.contains("no proof script was elaborated")));
        } else {
            assert_eq!(diagnostic.code, code);
        }
    }
}

#[test]
fn evidence_cache_keys_bind_the_base_item_and_exact_script() {
    let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
    let base = digest(DigestKind::Base, b"first");
    let key = cache_key(&base, "item", "omega");
    for changed in [
        cache_key(&base, "other", "omega"),
        cache_key(&base, "item", "simp"),
        cache_key(&digest(DigestKind::Base, b"second"), "item", "omega"),
    ] {
        assert_ne!(key, changed);
    }
    let directory = tmp.path().join("cache");
    store(&directory, &key, b"candidate");
    let file = directory.join(key.to_hex());
    assert_eq!(std::fs::read(&file).unwrap(), b"candidate");
    // A failed advisory write through a non-directory must leave the original intact.
    store(&file, &key, b"other");
    assert_eq!(std::fs::read(file).unwrap(), b"candidate");
    assert_eq!(std::fs::read_dir(directory).unwrap().count(), 1);
}

#[test]
fn stored_scripts_track_stale_goals_and_only_compilation_discards_orphans() {
    use std::fs;
    let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
    let root = tmp.path();
    fs::create_dir(root.join("src")).unwrap();
    let manifest = crate::commands::new::manifest("scripts")
        .replace(crate::native_proof::PROFILE, "saniwa/0.1");
    fs::write(root.join("Kamotsu.toml"), manifest).unwrap();
    fs::write(
        root.join("src/main.mkt"),
        "fn main() { assert true; assert false; }\n",
    )
    .unwrap();
    let load = || crate::load(root).unwrap_or_else(|e| panic!("{}", e.diagnostics.render(&e.map)));
    let original = generate(&load()).unwrap();
    let ids = original.goal_ids();
    assert_eq!(ids.len(), 2);
    let id = &ids[0];
    let current = original.bundle.goal(id).unwrap().digest;
    let prior = digest(DigestKind::Goal, b"old goal");
    let path = root.join("proofs/main/main.proof");
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    for recorded in [prior, current] {
        fs::write(&path, format!("-- @goal {id} {recorded}\nukehi_auto\n")).unwrap();
        let pkg = load();
        let generated = generate(&pkg).unwrap();
        let plans = plan(&pkg, &generated);
        assert_eq!(plans[0].id, *id);
        assert_eq!(plans[0].file.as_deref(), Some("proofs/main/main.proof"));
        assert_eq!(
            plans[0].proof,
            ProofRef::Script(ukehi::script_digest("ukehi_auto"))
        );
        assert_eq!(
            plans[0].stale,
            (recorded != current).then_some((prior, current))
        );
        assert!(matches!(plans[1].proof, ProofRef::Portfolio(_)));
        assert!(plans[1].file.is_none());
        assert_eq!(generated.base_digest(&prior), original.base_digest(&prior));
    }
    fs::write(root.join("src/main.mkt"), "fn main() {}\n").unwrap();
    let pkg = load();
    let errors = generate(&pkg).err().expect("orphaned script");
    assert!(errors.iter().any(|d| d.code == "U0104"));
    let mut goals = generate_goals(&pkg).unwrap();
    load_scripts(&pkg, &mut goals, true).unwrap();
    assert!(plan(&pkg, &goals).is_empty());
    fs::write(path, "-- @goal broken\n").unwrap();
    let errors = load_scripts(&load(), &mut goals, true).unwrap_err();
    assert!(errors
        .iter()
        .any(|d| d.message.contains("malformed header")));
}
