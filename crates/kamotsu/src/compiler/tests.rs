use super::*;
use crate::native::WorkDir;
use crate::report::Reporter;
use std::{fs, path::Path};

#[test]
fn reversing_conservation_reopens_each_return_and_both_positive_examples() {
    let scratch = WorkDir::create(&std::env::temp_dir()).unwrap();
    let root = scratch.path();
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/ledger");
    fs::copy(source.join("Kamotsu.toml"), root.join("Kamotsu.toml")).unwrap();
    fs::create_dir(root.join("src")).unwrap();
    for entry in fs::read_dir(source.join("src")).unwrap() {
        let entry = entry.unwrap();
        fs::copy(entry.path(), root.join("src").join(entry.file_name())).unwrap();
    }

    // An unlocked package uses the native producer and checker.
    let reporter = Reporter::silent();
    let ctx = Ctx::new(root.to_owned(), &reporter);
    let options = ProveOptions {
        cache: Some(root.join("witnesses")),
        jobs: prove::default_jobs(),
        replay_produced: true,
    };
    let replay = || {
        let package = ctx.load().unwrap();
        let goals = prove::generate_goals(&package).unwrap();
        let outcomes = attempt(
            &ctx,
            &package,
            &goals,
            Profile::Linear,
            &options,
            &|_| true,
            None,
        )
        .unwrap_or_else(|error| panic!("{:?}", error.diagnostics()));
        let refusal = admit(&package, &goals, &outcomes, crate::report::GoalHints::default())
            .err()
            .map(|e| (e.exit_status(), e.count));
        let results = goals
            .obligations
            .list
            .iter()
            .zip(&outcomes)
            .map(|(obligation, outcome)| {
                (obligation.id.clone(), outcome.as_ref().unwrap().accepted())
            })
            .collect::<Vec<_>>();
        (results, refusal)
    };
    let (before, refusal) = replay();
    assert_eq!(refusal, None);
    assert_eq!(before.len(), 77);
    let source = root.join("src/ledger.spec.mkt");
    let spec = fs::read_to_string(&source).unwrap();
    let conservation = "ensures sum(ledger) == sum(old(ledger));";
    assert_eq!(spec.matches(conservation).count(), 1);
    fs::write(
        source,
        spec.replace(conservation, "ensures sum(ledger) != sum(old(ledger));"),
    )
    .unwrap();

    let (after, refusal) = replay();
    assert_eq!(refusal, Some((FAILURE, 5)));
    assert_eq!(before.len(), after.len());
    let mut reopened = Vec::new();
    for ((old_id, was_accepted), (new_id, accepted)) in before.iter().zip(&after) {
        assert_eq!(old_id, new_id);
        assert!(*was_accepted);
        if !accepted {
            reopened.push(new_id.as_str());
        }
    }
    assert_eq!(
        reopened,
        [
            "ledger::transfer#s4.postcondition.6",
            "ledger::transfer#s10.postcondition.6",
            "ledger::transfer#s23.postcondition.6",
            "ledger::@example1#d.example.3",
            "ledger::@example2#d.example.3",
        ]
    );
    assert!(!root.join("Kamotsu.lock").exists());
}
