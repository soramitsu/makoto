// Observe the real linked package through the public compiler interfaces.
use makoto_front::{check_linked_package_with_std, source_map, LanguageProfile, Options};
use makoto_interp::{AllocFailure, Interpreter};
use serde_json::json;
use std::{env, fmt::Write, fs, path::Path};

fn observe(files: &[(String, Vec<u8>)], out: Option<&Path>) -> (ukehi::LeanBundle, String) {
    let admitted = out.is_some();
    let input = files
        .iter()
        .map(|(name, bytes)| (name.as_str(), bytes.as_slice()))
        .collect::<Vec<_>>();
    let libraries = ["collections".to_string(), "string".to_string()];
    let checked = check_linked_package_with_std(
        LanguageProfile::V0_2,
        &input,
        &Options {
            package: "kvstore".into(),
            granted: None,
        },
        &libraries,
        &libraries.iter().cloned().collect(),
    )
    .unwrap_or_else(|ds| panic!("{}", ds.render(&source_map(&input))));
    let p = &checked.program;
    makoto_validate::validate(p).unwrap();
    let read = checked.surface.declarations.iter()
        .find(|(name, _)| name.module == "kvstore" && name.name == "get")
        .expect("missing store read declaration").1;
    assert!(matches!(&read.data, makoto_front::surface::Data::Callable(c)
        if c.err_only_on_alloc_failure), "missing get allocation guarantee");
    // Check the countdown decision and the resulting availability of
    // unfolding equations. A well-typed mutant must reach both checks.
    let table = ukehi::Countdowns::from_program(p).unwrap();
    let definitions = ukehi::DefinitionBodies::from_program(p).unwrap();
    for (module, name, expected) in [
        ("collections", "include_entries", true),
        ("collections", "chain_valid", true),
        ("kvstore", "replay", admitted),
    ] {
        let reason = (!expected).then_some("unsupported recursive measure");
        assert_eq!(table.contains(module, name), expected, "{module}::{name}");
        assert_eq!(table.blocked_reason(module, name), reason);
        assert_eq!(definitions.recursive_refusal(module, name), reason);
    }
    let obs = ukehi::enumerate_with(p, ukehi::Rules::V2).unwrap();
    let bundle = ukehi::emit_with_jobs(p, &obs, 1).unwrap();
    assert!(obs
        .list
        .iter()
        .map(|o| &o.id)
        .eq(bundle.goal_names.iter().map(|g| &g.id)));
    let (_, rest) = bundle.defs.split_once("def m_kvstore.sf_replay ").unwrap();
    let (replay, _) = rest.split_once("\n\n").unwrap();
    assert_eq!(replay.contains("match hbranch : "), admitted);
    assert_eq!(
        replay.contains("refine Makoto.Termination.embedLast"),
        admitted
    );
    assert_eq!(
        replay.contains("decreasing_by makoto_decreasing"),
        !admitted
    );
    let mut inventory = String::new();
    if let Some(out) = out {
        // Run the same validated program that supplied every theorem type.
        // Failures are zero-based internally and one-based in the CLI.
        let mut runs = Vec::new();
        for fail_at in std::iter::once(None).chain((1..=28).map(Some)) {
            let fault = fail_at.map_or(AllocFailure::Never, |n| AllocFailure::At(n - 1));
            let mut stdout = Vec::new();
            let entry = Interpreter::new(p).unwrap().with_alloc_failure(fault)
                .run_entry(&mut stdout).unwrap();
            let run = entry.run;
            assert!(run.contracts_ok() && run.unknown.is_empty()
                && run.conformance.is_empty() && run.dropped_records == 0);
            assert_eq!(stdout, run.output);
            runs.push(json!({
                "fail_at": fail_at, "allocations": run.allocations,
                "stdout": stdout, "stderr": run.stderr,
                "status": entry.exit_status.expect("demo did not return"),
            }));
        }
        let traces = json!({"core": p.digest().unwrap().to_string(), "runs": runs});
        fs::write(out.join("traces.json"), serde_json::to_vec(&traces).unwrap()).unwrap();
        fs::write(out.join("core.json"), p.to_canonical_json().unwrap()).unwrap();
        let generated = makoto_cgen::emit_c(p, makoto_cgen::Mode::Release).unwrap();
        fs::write(out.join("process.c"), generated).unwrap();
        // Definition admission cannot discharge or replace the ordinary
        // termination obligation for the recursive edge.
        let edge = bundle.goal("kvstore::replay#d.termination.1").unwrap();
        assert_eq!(
            edge.digest.to_string(),
            "sha256:f70705bf9e2681487281b1eceaea82d397642849b9d85e2867d605701b06469c"
        );
        let parallel = ukehi::emit_with_jobs(p, &obs, 12).unwrap();
        assert_eq!(bundle.defs, parallel.defs);
        assert_eq!(bundle.goals, parallel.goals);
        assert_eq!(bundle.goal_digests(), parallel.goal_digests());
        for (o, g) in obs.list.iter().zip(&bundle.goal_names) {
            writeln!(inventory, "{}\t{}\t{}", o.id, o.class.as_str(), g.digest).unwrap();
        }
    }
    (bundle, inventory)
}

fn main() {
    let mut args = env::args_os().skip(1);
    let out = std::path::PathBuf::from(args.next().expect("temporary output directory"));
    let files = args
        .map(|path| {
            let name = std::path::Path::new(&path)
                .file_name()
                .unwrap()
                .to_str()
                .unwrap();
            (format!("src/{name}"), fs::read(&path).unwrap())
        })
        .collect::<Vec<_>>();
    let (bundle, inventory) = observe(&files, Some(&out));
    fs::write(out.join("inventory.tsv"), inventory).unwrap();
    assert_eq!(bundle.goal_names.len(), 2031);
    for item in ["view", "restore", "replay", "origin"] {
        let id = format!("kvstore::{item}#d.refinement.1");
        let goal = bundle.goal(&id).expect("missing store refinement");
        fs::write(
            out.join(format!("{item}.goal")),
            format!("{}\n{}", goal.digest, goal.statement),
        )
        .unwrap();
    }
    let mut history = 0;
    for goal in &bundle.goal_names {
        let Some(id) = goal.id.strip_prefix("kvstore::") else {
            continue;
        };
        if id.starts_with("push_node#")
            || id.starts_with("next_depth#")
            || id == "replay#d.termination.1"
            || id == "replay_one#d.lemma.1"
            || id == "rollback_insert#d.lemma.1"
            || id == "rollback_delete#d.lemma.1"
        {
            fs::write(
                out.join(format!("{id}.goal")),
                format!("{}\n{}", goal.digest, goal.statement),
            )
            .unwrap();
            history += 1;
        }
    }
    assert_eq!(history, 16);
    // Include every side condition emitted for these map and sequence laws.
    let helpers = [
        "collections::insert_commute",
        "collections::insert_overwrite",
        "collections::remove_commute",
        "collections::remove_override",
        "collections::remove_absent",
        "collections::insert_here",
        "collections::insert_unrelated",
        "collections::empty_has_no_key",
        "collections::other_key_stays_absent",
        "collections::remove_new",
        "collections::concat_length",
        "collections::concat_before",
        "collections::concat_after",
        "collections::last_after_push",
        "collections::prefix_after_push",
        "collections::sub_length",
        "collections::sub_index",
        "collections::same_entry",
        "collections::other_entry",
        "collections::same_cell",
        "collections::other_cell",
    ];
    // Select every return and its validity obligation. A new return site
    // must be added to the independent Lean check before this audit passes.
    let exits = bundle
        .goal_names
        .iter()
        .filter_map(|g| g.id.split_once(".postcondition."))
        .map(|(site, _)| site)
        .filter(|site| site.starts_with("kvstore::put#") || site.starts_with("kvstore::delete#"))
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(exits.len(), 13);
    let mut results = 0;
    let mut laws = 0;
    let mut lookups = 0;
    let mut updates = 0;
    let mut examples = 0;
    for goal in &bundle.goal_names {
        let id = &goal.id;
        let method = id.strip_prefix("collections::collections::HashMap<string::String,Vec<u8>>::");
        let returns = |name: &str| {
            method.is_some_and(|item| item.starts_with(name) && item.contains(".postcondition."))
        };
        let lookup = id == "collections::table_hit#d.lemma.1"
            || id == "collections::table_miss#d.lemma.1"
            || returns("try_get_clone#");
        let update = returns("try_insert#")
            || returns("remove#")
            || [
                "collections::table_equal#d.lemma.",
                "collections::pushed_table#d.lemma.",
                "collections::replaced_table#d.lemma.",
                "collections::erase_table#d.lemma.",
            ]
            .iter()
            .any(|name| id.starts_with(name));
        let law = id
            .split_once('#')
            .is_some_and(|(item, _)| helpers.contains(&item));
        let result = [
            "kvstore::failed_put#",
            "kvstore::successful_put#",
            "kvstore::delete_result#",
            "kvstore::put#s62.precondition.",
            "kvstore::put#s69.assert.",
            "kvstore::put#s71.precondition.",
            "kvstore::delete#s43.assert.",
            "kvstore::delete#s52.precondition.",
        ]
        .iter()
        .any(|site| id.starts_with(site))
            || id
                .split_once('.')
                .is_some_and(|(site, _)| exits.contains(site));
        let example = id.starts_with("collections::@example");
        // Include both local modules and all five HashMap operations, even
        // when a call or branch precedes a separately checked return site.
        let local = id.starts_with("kvstore::") || id.starts_with("main::");
        if local || method.is_some() || lookup || update || law || example {
            examples += usize::from(example);
            fs::write(
                out.join(format!("{id}.goal")),
                format!("{}\n{}", goal.digest, goal.statement),
            )
            .unwrap();
            lookups += usize::from(lookup);
            updates += usize::from(update);
            laws += usize::from(law);
            results += usize::from(result);
        }
    }
    assert_eq!(lookups, 4);
    assert_eq!(updates, 16);
    assert_eq!(laws, 49);
    assert_eq!(results, 92);
    assert_eq!(examples, 42);
    // Each changed program still typechecks. A weaker guard, a rank
    // colliding with the empty case, an unchanged argument and a second
    // self-call on the empty branch each invalidate the original descent.
    for (before, after) in [
        ("r.depth < n.depth", "r.depth <= n.depth"),
        ("Some(n) => n.depth + 1", "Some(n) => n.depth + 0"),
        ("n.prev), n.rest)", "n.prev), u)"),
        ("None => m,", "None => replay(m, u),"),
    ] {
        let mut changed = files.clone();
        let (_, bytes) = changed
            .iter_mut()
            .find(|(name, _)| name == "src/kvstore.spec.mkt")
            .unwrap();
        let source = std::str::from_utf8(bytes).unwrap();
        assert_eq!(source.matches(before).count(), 1, "{before}");
        *bytes = source.replace(before, after).into_bytes();
        observe(&changed, None);
    }
    print!("{}", bundle.defs);
}
