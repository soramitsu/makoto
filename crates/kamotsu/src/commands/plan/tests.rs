use super::*;
use crate::approval::Expectation;
use crate::native::WorkDir;
use crate::package::Replacement;
use crate::report::Reporter;
use std::{fmt::Write as _, fs, path::Path};

fn library(base: &Path, directory: &str, name: &str, dependencies: &[&str]) -> PathBuf {
    let root = base.join(directory);
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(root.join(format!("src/{name}.mkt")), "").unwrap();
    let mut manifest = format!(
        "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2027\"\n\n\
         [toolchain]\nmakoto = \"0.1.0\"\n\n[library]\nmodules = [\"{name}\"]\n\n[dependencies]\n"
    );
    for dependency in dependencies {
        writeln!(manifest, "{dependency} = {{ path = \"../{dependency}\" }}").unwrap();
    }
    fs::write(root.join("Kamotsu.toml"), manifest).unwrap();
    root
}

#[test]
fn replacing_a_leaf_binds_both_source_trees_even_when_only_the_displaced_one_changes() {
    let scratch = WorkDir::create(&std::env::temp_dir()).unwrap();
    let base = scratch.path();
    let root = library(base, "app", "app", &["leaf"]);
    let original = library(base, "leaf", "leaf", &[]);
    let mirror = library(base, "mirror", "leaf", &[]);
    let reporter = Reporter::silent();
    let mut ctx = Ctx::new(root, &reporter);
    let output = base.join("plan.json");
    let opts = PlanOptions {
        emit: Some(output.clone()),
        class: Some("check".into()),
        ..Default::default()
    };
    let emit = |ctx: &Ctx| {
        assert_eq!(run_requested(ctx, &opts), SUCCESS);
        PlanRecord::parse(&fs::read(&output).unwrap()).unwrap()
    };
    let ordinary = emit(&ctx);
    ctx.request.replace.push(Replacement {
        package: "leaf".into(),
        directory: mirror,
    });
    let reviewed = emit(&ctx);
    assert_ne!(ordinary.approval_digest(), reviewed.approval_digest());
    let [replacement] = reviewed.replaced.as_slice() else {
        panic!("expected one replacement")
    };
    assert_eq!(replacement.package, "leaf");
    assert_eq!(replacement.displaced, Some(replacement.replacement));
    fs::write(original.join("src/leaf.mkt"), "pub const LIMIT: u8 = 42;\n").unwrap();
    let changed = emit(&ctx);
    assert_eq!(changed.packages, reviewed.packages);
    assert_eq!(changed.replaced[0].replacement, replacement.replacement);
    assert_ne!(changed.replaced[0].displaced, replacement.displaced);
    assert_ne!(changed.approval_digest(), reviewed.approval_digest());
    assert_eq!(why(&ctx, "leaf", false), SUCCESS);
    assert_eq!(why(&ctx, "absent", true), FAILURE);
    assert!(!ctx.root.join("Kamotsu.lock").exists());
    assert!(!ctx.target().exists());
}

#[test]
fn release_approval_refuses_a_changed_library_and_preserves_the_reviewed_record() {
    let scratch = WorkDir::create(&std::env::temp_dir()).unwrap();
    let root = library(scratch.path(), "words", "words", &[]);
    fs::write(
        root.join("src/words.mkt"),
        "#[test]\nfn check_limit() { assert 1u8 < 2u8; }\n",
    )
    .unwrap();
    let reporter = Reporter::silent();
    let mut ctx = Ctx::new(root, &reporter);
    let output = scratch.path().join("reviewed.json");
    let mut opts = PlanOptions {
        release: true,
        emit: Some(output.clone()),
        ..Default::default()
    };
    assert_eq!(run_requested(&ctx, &opts), SUCCESS);
    let bytes = fs::read(&output).unwrap();
    let reviewed = PlanRecord::parse(&bytes).unwrap();
    assert_eq!(reviewed.canonical().as_bytes(), bytes);
    assert_eq!(reviewed.operation, "release");
    assert!(reviewed.native.is_none() && reviewed.kernel.is_none());
    opts.class = Some("test-native".into());
    assert_eq!(run_requested(&ctx, &opts), crate::commands::USAGE);
    ctx.request.expect = Some(Expectation {
        digest: reviewed.approval_digest(),
        plan_file: Some(output.clone()),
    });
    assert_eq!(run_with_profile(&ctx, true, false, None), SUCCESS);
    let release = crate::release::ReleaseOptions {
        locked: false,
        prove: crate::prove::ProveOptions {
            cache: None,
            jobs: 1,
            replay_produced: true,
        },
    };
    ctx.request.unreviewed = true;
    let published = crate::release::release(&ctx, &release).unwrap();
    let verify = || crate::verify::run(&ctx, &published.ofuda, &published.artifact, None);
    assert_eq!(verify(), SUCCESS);
    let lock = ctx.root.join("Kamotsu.lock");
    let lock_bytes = fs::read(&lock).unwrap();
    let receipt = fs::read(&published.ofuda).unwrap();
    fs::write(
        ctx.root.join("src/words.mkt"),
        "pub const LIMIT: u8 = 42;\n",
    )
    .unwrap();
    assert_eq!(run_with_profile(&ctx, true, false, None), FAILURE);
    assert_eq!(
        crate::release::release(&ctx, &release).unwrap_err(),
        FAILURE
    );
    assert_eq!(verify(), FAILURE);
    assert_eq!(fs::read(lock).unwrap(), lock_bytes);
    assert_eq!(fs::read(&published.ofuda).unwrap(), receipt);
    fs::remove_file(ctx.root.join("Kamotsu.toml")).unwrap();
    assert_eq!(run_with_profile(&ctx, true, false, None), FAILURE);
    assert_eq!(fs::read(output).unwrap(), bytes);
}

#[test]
fn sampled_dependency_paths_cover_distinct_declarers_and_omit_unrelated_branches() {
    let scratch = WorkDir::create(&std::env::temp_dir()).unwrap();
    let base = scratch.path();
    for name in ["leaf", "unrelated"] {
        library(base, name, name, &[]);
    }
    for name in ["alpha", "beta", "gamma"] {
        library(base, name, name, &["leaf"]);
    }
    for name in ["east", "west"] {
        library(base, name, name, &["alpha", "beta", "gamma", "unrelated"]);
    }
    let reporter = Reporter::silent();
    let ctx = Ctx::new(library(base, "app", "app", &["east", "west"]), &reporter);
    let graph = discover(&ctx).unwrap();
    let counts = path_counts(&graph, "leaf");
    assert_eq!(counts["app"], BigUint::from(6u8));
    assert_eq!(counts["unrelated"], BigUint::from(0u8));
    let sample = representative_paths(&graph, &counts, "leaf");
    assert_eq!(sample.len(), SAMPLE_PATHS);
    let mut all = BTreeSet::new();
    visit_paths(&graph, &counts, "leaf", &mut vec!["app"], &mut |path| {
        all.insert(path.to_vec())
    });
    assert_eq!(all.len(), 6);
    let mut prefix = vec!["app"];
    let mut first = Vec::new();
    assert!(!visit_paths(&graph, &counts, "leaf", &mut prefix, &mut |path| {
        first.push(path.to_vec());
        first.len() < 2
    }));
    assert_eq!(prefix, ["app"]);
    assert_eq!(first, [
        ["app", "east", "alpha", "leaf"],
        ["app", "east", "beta", "leaf"],
    ]);
    assert!(sample.iter().all(|p| all.contains(p)));
    let declarers: BTreeSet<_> = sample.iter().map(|path| path[path.len() - 2]).collect();
    assert_eq!(declarers, BTreeSet::from(["alpha", "beta", "gamma"]));
    assert_eq!(why(&ctx, "leaf", true), SUCCESS);
}
