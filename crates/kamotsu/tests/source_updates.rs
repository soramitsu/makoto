//! Apply only the exact source graph reviewed for this root. Fixtures use local Git objects.
mod common;
#[path = "fixtures/registry_ranges.rs"]
mod registry_ranges;

use common::{kamotsu, Dir, Run};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn git(dir: &Path, args: &[&str]) -> String {
    let result = Command::new("git")
        .current_dir(dir)
        .args([
            "-c",
            "commit.gpgsign=false",
            "-c",
            "core.hooksPath=/dev/null",
            "-c",
            "user.name=Test",
            "-c",
            "user.email=test@example.invalid",
        ])
        .args(args)
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "git {args:?}: {}",
        String::from_utf8_lossy(&result.stderr)
    );
    String::from_utf8(result.stdout)
        .unwrap()
        .trim_end()
        .to_string()
}

fn manifest(name: &str, dependencies: &[&str]) -> String {
    let mut s = format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2027\"\n[toolchain]\nmakoto = \"0.1.0\"\n[library]\nmodules = [\"{name}\"]\n[dependencies]\n");
    for dep in dependencies {
        s.push_str(&format!("{dep} = {{ path = \"../{dep}\" }}\n"));
    }
    s
}

fn repository(parent: &Path, name: &str, dependencies: &[&str]) -> PathBuf {
    let dir = parent.join(name);
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::write(dir.join("Kamotsu.toml"), manifest(name, dependencies)).unwrap();
    fs::write(dir.join(format!("src/{name}.mkt")), "").unwrap();
    git(&dir, &["init", "--quiet", "--object-format=sha1"]);
    git(
        &dir,
        &[
            "remote",
            "add",
            "origin",
            &format!("https://github.com/example/{name}.git"),
        ],
    );
    commit(&dir);
    dir
}

fn commit(dir: &Path) {
    git(dir, &["add", "--all"]);
    git(dir, &["commit", "--quiet", "-m", "fixture"]);
}

/// Independent implementation of the catalog's ordered mode/path/content digest.
fn catalog(parent: &Path, names: &[&str]) -> BTreeMap<String, String> {
    let mut pins = BTreeMap::new();
    for &name in names {
        let repo = parent.join(name);
        let mut hash = Sha256::new();
        for line in git(&repo, &["ls-files", "--stage"]).lines() {
            let (meta, file) = line.split_once('\t').unwrap();
            let (mode, _) = meta.split_once(' ').unwrap();
            hash.update(mode);
            hash.update(b" ");
            hash.update(file);
            hash.update(b"\0");
            hash.update(Sha256::digest(fs::read(repo.join(file)).unwrap()));
        }
        let revision = git(&repo, &["rev-parse", "HEAD"]);
        pins.insert(name.to_owned(), format!("[libraries.{name}]\nurl = \"https://github.com/example/{name}.git\"\nrevision = \"{revision}\"\nsha256 = \"{:x}\"\n", hash.finalize()));
    }
    pins
}

fn write_catalog(path: &Path, entries: &BTreeMap<String, String>) {
    fs::write(path, entries.values().cloned().collect::<String>()).unwrap();
}

fn ok(run: Run, kind: &str) -> Value {
    assert_eq!(run.code, 0, "{}", run.summary());
    run.record(kind).expect(kind).clone()
}

#[test]
fn update_preserves_unrelated_pins_and_requires_the_reviewed_start_and_proposal() {
    let scratch = Dir::new("exact-update");
    let repos = scratch.path().join("catalog");
    let control = scratch.path().join("control");
    fs::create_dir(&control).unwrap();
    repository(&repos, "root", &["leaf", "stable"]);
    let leaf = repository(&repos, "leaf", &[]);
    let stable = repository(&repos, "stable", &[]);
    repository(&repos, "extra", &[]);
    let names = ["root", "leaf", "stable", "extra"];
    let original = catalog(&repos, &names);
    let index = repos.join("sources.toml");
    write_catalog(&index, &original);
    let index_arg = index.to_str().unwrap();
    let lock = control.join("Kamotsu.sources.lock");
    let fetched = ok(
        kamotsu(
            &control,
            &["fetch", "--catalog", index_arg, "--root", "root"],
        ),
        "fetch",
    );
    assert_eq!(fetched["packages"].as_object().unwrap().len(), 3);
    let initial = fs::read(&lock).unwrap();
    assert!(!control.join("Kamotsu.lock").exists());

    let mut m = manifest("leaf", &["extra"]);
    m.push_str("[capabilities]\nio = true\n");
    fs::write(leaf.join("Kamotsu.toml"), m).unwrap();
    fs::write(
        leaf.join("Kotowari.toml"),
        "[specification]\npositive_examples = 2\n",
    )
    .unwrap();
    commit(&leaf);
    fs::write(stable.join("README.md"), "documentation edit\n").unwrap();
    commit(&stable);
    let proposed = catalog(&repos, &names);
    write_catalog(&index, &proposed);
    // The source importer must take committed bytes even when the checkout has local edits.
    fs::write(leaf.join("Kamotsu.toml"), "invalid local draft").unwrap();
    let preview = |name| {
        ok(
            kamotsu(
                &control,
                &["update", name, "--catalog", index_arg, "--preview"],
            ),
            "update",
        )
    };
    let apply = |name, id: &str| {
        kamotsu(
            &control,
            &["update", name, "--catalog", index_arg, "--apply", id],
        )
    };
    // A checkout of the reviewed lock can preview immediately using available Git objects.
    fs::rename(
        control.join("objects"),
        scratch.path().join("removed-initial-objects"),
    )
    .unwrap();
    let leaf_review = preview("leaf");
    let leaf_id = leaf_review["proposal_digest"].as_str().unwrap();
    assert_eq!(leaf_review["proof_impact"], "pending");
    assert_eq!(leaf_review["affected_roots"], serde_json::json!(["root"]));
    for field in ["pins", "policies", "capabilities"] {
        let rows = leaf_review[field].as_array().unwrap();
        assert!(rows.iter().any(|r| r["package"] == "leaf"), "{leaf_review}");
        assert!(
            !rows.iter().any(|r| r["package"] == "stable"),
            "{leaf_review}"
        );
    }
    assert_eq!(
        leaf_review["edges"],
        serde_json::json!([{"from":"leaf", "to":"extra", "old":null,"new":"../extra"}])
    );
    assert!(leaf_review["pins"]
        .as_array()
        .unwrap()
        .iter()
        .any(|r| r["package"] == "extra" && r["old"].is_null()));
    assert_eq!(fs::read(&lock).unwrap(), initial);
    assert_ne!(
        kamotsu(&control, &["fetch", "--catalog", index_arg]).code,
        0
    );
    assert_eq!(fs::read(&lock).unwrap(), initial);
    // Already-cached bytes cannot prove that an unrelated revision actually supplied them.
    let mut fake = proposed.clone();
    fake.insert(
        "leaf".to_string(),
        proposed["leaf"].replace(&git(&leaf, &["rev-parse", "HEAD"]), &"1".repeat(40)),
    );
    write_catalog(&index, &fake);
    assert_eq!(
        kamotsu(
            &control,
            &["update", "leaf", "--catalog", index_arg, "--preview"]
        )
        .code,
        1
    );
    assert_eq!(fs::read(&lock).unwrap(), initial);
    let mut altered = proposed.clone();
    altered.insert("leaf".into(), original["leaf"].clone());
    write_catalog(&index, &altered);
    assert_ne!(apply("leaf", leaf_id).code, 0);
    assert_eq!(fs::read(&lock).unwrap(), initial);
    write_catalog(&index, &proposed);

    let stable_review = preview("stable");
    assert_eq!(stable_review["pins"].as_array().unwrap().len(), 1);
    assert_eq!(stable_review["source_snapshots"], serde_json::json!([]));
    ok(
        apply("stable", stable_review["proposal_digest"].as_str().unwrap()),
        "update",
    );
    let updated = fs::read(&lock).unwrap();
    assert_ne!(updated, initial);
    assert_ne!(apply("leaf", leaf_id).code, 0);
    assert_eq!(fs::read(&lock).unwrap(), updated);
    let revised = preview("leaf");
    let final_lock = ok(
        apply("leaf", revised["proposal_digest"].as_str().unwrap()),
        "update",
    );
    assert_eq!(final_lock["applied"], true);
    assert_eq!(final_lock["proposal_digest"], revised["proposal_digest"]);
    fs::rename(&repos, scratch.path().join("removed-repositories")).unwrap();
    let offline = ok(kamotsu(&control, &["fetch"]), "fetch");
    assert_eq!(offline["packages"].as_object().unwrap().len(), 4);
    assert_eq!(offline["source_lock"], revised["proposed_lock"]);
    assert!(!control.join("Kamotsu.lock").exists());
    let plan = ok(kamotsu(&control, &["plan"]), "plan");
    assert_eq!(plan["packages"].as_array().unwrap().len(), 4);
}

#[test]
fn initial_fetch_keeps_existing_sources_and_refuses_a_bad_archive_digest() {
    let tmp = Dir::new("refuse-source-fetch");
    let root = repository(tmp.path(), "p", &[]);
    let pins = catalog(tmp.path(), &["p"]);
    let index = tmp.path().join("sources.toml");
    write_catalog(&index, &pins);
    let args = ["fetch", "--catalog", index.to_str().unwrap(), "--root", "p"];
    assert_eq!(kamotsu(&root, &args).code, 1);
    assert!(!root.join("Kamotsu.sources.lock").exists());
    let control = tmp.path().join("control");
    fs::create_dir(&control).unwrap();
    let text = fs::read_to_string(&index).unwrap();
    let start = text.find("sha256 = \"").unwrap() + "sha256 = \"".len();
    fs::write(
        &index,
        format!(
            "{}{}{}",
            &text[..start],
            "0".repeat(64),
            &text[start + 64..]
        ),
    )
    .unwrap();
    assert_eq!(kamotsu(&control, &args).code, 1);
    assert!(!control.join("Kamotsu.sources.lock").exists());
    write_catalog(&index, &pins);
    ok(kamotsu(&control, &args), "fetch");
}

#[test]
fn pinned_release_and_its_source_export_verify_after_relocation() {
    let tmp = Dir::new("portable-source-release");
    let upstream = tmp.path().join("repositories");
    let control = tmp.path().join("control");
    let verifier = tmp.path().join("unrelated-empty-project");
    fs::create_dir(&control).unwrap();
    fs::create_dir(&verifier).unwrap();
    repository(&upstream, "root", &["leaf"]);
    let leaf = repository(&upstream, "leaf", &[]);
    fs::write(
        leaf.join("README.md"),
        "Review the upstream metadata too.\n",
    )
    .unwrap();
    fs::write(leaf.join("src/leaf.mkt"), "pub fn value() -> u8 { 12 }\n").unwrap();
    fs::write(leaf.join("src/leaf.spec.mkt"), "pub fn value() -> u8 ensures result == 12;\nexample value() == 12;\nexample value() != 11;\n").unwrap();
    commit(&leaf);
    let catalog_path = upstream.join("sources.toml");
    write_catalog(&catalog_path, &catalog(&upstream, &["root", "leaf"]));
    let fetch = ok(
        kamotsu(
            &control,
            &[
                "fetch",
                "--catalog",
                catalog_path.to_str().unwrap(),
                "--root",
                "root",
            ],
        ),
        "fetch",
    );
    let expected = fetch["source_lock"].as_str().unwrap();
    let export = tmp.path().join("export");
    let export_args = ["bundle", "export", export.to_str().unwrap()];
    ok(kamotsu(&control, &export_args), "source-bundle");
    assert_eq!(kamotsu(&control, &export_args).code, 1);
    let release = ok(
        common::kamotsu_without_lean(&control, &["build", "--release", "--native-proofs"]),
        "release",
    );
    assert!(release["obligations"].as_u64().unwrap() > 0);
    let locked = || common::kamotsu_without_lean(&control, &["build", "--release", "--locked"]);
    assert_eq!(ok(locked(), "release"), release);
    let published_readme = control
        .join("target/release/root.sources/objects")
        .join(fetch["packages"]["leaf"]["sha256"].as_str().unwrap())
        .join("README.md");
    let intact = fs::read(&published_readme).unwrap();
    fs::write(&published_readme, "corrupted after publication").unwrap();
    let link = control.join("target/release");
    let linked = fs::read_link(&link).unwrap();
    let generation = control.join("target").join(&linked);
    assert_eq!(release["generation"], generation.to_str().unwrap());
    assert_eq!(release["link"], link.to_str().unwrap());
    assert_eq!(release["dir"], release["generation"]);
    let refused = locked();
    assert_eq!(refused.code, 1, "{}", refused.summary());
    let divergent = refused.record("release-divergent").unwrap();
    assert_eq!(divergent["package"], "root");
    assert_eq!(divergent["ofuda"], release["ofuda"]);
    assert_eq!(divergent["generation"], release["generation"]);
    let path = published_readme.strip_prefix(&link).unwrap().to_str().unwrap();
    assert_eq!(divergent["path"], path);
    let message = refused.messages_of("K0306").join("\n");
    for part in [generation.to_str().unwrap(), path, "does not hold the bytes its name certifies", "remove that directory and release again"] {
        assert!(message.contains(part), "{message}");
    }
    assert_eq!(fs::read_link(&link).unwrap(), linked);
    assert_eq!(fs::read(&published_readme).unwrap(), b"corrupted after publication");
    fs::remove_dir_all(&generation).unwrap();
    let human = Command::new(env!("CARGO_BIN_EXE_kamotsu"))
        .current_dir(&control)
        .args(["build", "--release", "--locked"])
        .env("ELAN_HOME", control.join("absent-elan"))
        .env("KAMOTSU_EVIDENCE_CACHE", "off")
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&human.stderr);
    assert!(human.status.success(), "{stderr}");
    assert!(stderr.lines().any(|line| line.contains("published release") && line.contains(link.to_str().unwrap()) && line.contains(generation.to_str().unwrap())), "{stderr}");
    assert_eq!(fs::read(published_readme).unwrap(), intact);
    let relocated = tmp.path().join("relocated-release");
    fs::rename(
        control.join("target/release").canonicalize().unwrap(),
        &relocated,
    )
    .unwrap();
    fs::rename(&control, tmp.path().join("removed-control")).unwrap();
    fs::rename(&upstream, tmp.path().join("removed-upstream")).unwrap();
    let source_only = tmp.path().join("relocated-sources");
    fs::rename(export, &source_only).unwrap();
    let source_check = |path: &Path| {
        ok(
            common::kamotsu_without_lean(
                &verifier,
                &[
                    "bundle",
                    "verify",
                    path.to_str().unwrap(),
                    "--expect-source-lock",
                    expected,
                ],
            ),
            "source-bundle-check",
        )
    };
    let shipped = relocated.join("root.sources");
    let original = source_check(&source_only);
    assert_eq!(original, source_check(&shipped));
    assert_eq!(original["source_lock"], expected);
    let cert = relocated.join("root.ofuda");
    let artifact = relocated.join("root");
    let verify = |id: &str| {
        common::kamotsu_without_lean(
            &verifier,
            &[
                "verify",
                cert.to_str().unwrap(),
                artifact.to_str().unwrap(),
                "--expect-source-lock",
                id,
            ],
        )
    };
    assert_eq!(ok(verify(expected), "verify")["outcome"], "accepted");
    assert_eq!(verify(&format!("sha256:{}", "0".repeat(64))).code, 1);
    let leaf_object = shipped
        .join("objects")
        .join(fetch["packages"]["leaf"]["sha256"].as_str().unwrap());
    fs::write(
        leaf_object.join("README.md"),
        "modified upstream metadata\n",
    )
    .unwrap();
    assert_eq!(verify(expected).code, 1);
    assert_eq!(
        common::kamotsu_without_lean(&verifier, &["bundle", "verify", shipped.to_str().unwrap()])
            .code,
        1
    );
    // A different supplied source export remains independently valid.
    assert_eq!(source_check(&source_only), original);
}

#[test]
fn workspace_plans_and_builds_pinned_and_editable_members() {
    let tmp = Dir::new("pinned-workspace");
    let editable = repository(tmp.path(), "root", &[]);
    let index = tmp.path().join("sources.toml");
    write_catalog(&index, &catalog(tmp.path(), &["root"]));
    let control = tmp.path().join("pinned");
    fs::create_dir(&control).unwrap();
    ok(
        kamotsu(
            &control,
            &[
                "fetch",
                "--catalog",
                index.to_str().unwrap(),
                "--root",
                "root",
            ],
        ),
        "fetch",
    );
    fs::write(editable.join("src/root.mkt"), "// editable copy\n").unwrap();
    fs::write(
        tmp.path().join("Kamotsu.workspace.toml"),
        "[workspace]\nmembers = [\"pinned\", \"root\"]\n",
    )
    .unwrap();

    let pinned = ok(kamotsu(&control, &["plan"]), "plan");
    let mutable = ok(kamotsu(&editable, &["plan"]), "plan");
    assert_ne!(pinned["plan_digest"], mutable["plan_digest"]);
    let all = kamotsu(tmp.path(), &["plan", "--workspace"]);
    assert_eq!(all.code, 0, "{}", all.summary());
    let plans: Vec<_> = all
        .messages
        .iter()
        .filter(|r| r["kind"] == "plan")
        .collect();
    assert_eq!(plans, [&pinned, &mutable]);
    let selected = ok(
        kamotsu(tmp.path(), &["plan", "--workspace", "--member", "pinned"]),
        "plan",
    );
    assert_eq!(selected, pinned);
    let build = kamotsu(tmp.path(), &["build", "--workspace"]);
    assert_eq!(build.code, 0, "{}", build.summary());
    for (dir, plan) in [(&control, pinned), (&editable, mutable)] {
        let history = ok(kamotsu(dir, &["why", "--rebuild", "check"]), "rebuild");
        assert_eq!(history["plan_digest"], plan["plan_digest"]);
    }
}

#[test]
fn generator_planning_tracks_auxiliary_inputs_without_executing_the_tool() {
    let temp = Dir::new("generator-graph");
    let repos = temp.path().join("repos");
    let root = repository(&repos, "consumer", &["leaf"]);
    let leaf = repository(&repos, "leaf", &[]);
    fs::create_dir(leaf.join("tools")).unwrap();
    let tool = b"an invalid Wasm module";
    let tool_digest = format!("{:x}", Sha256::digest(tool));
    fs::write(leaf.join("tools/gen.wasm"), tool).unwrap();
    fs::write(leaf.join("schema.txt"), b"a\n").unwrap();
    let generator_manifest = |inputs: &str| {
        format!("{}\n[generator]\ntool = \"tools/gen.wasm\"\ntool_sha256 = \"{tool_digest}\"\ninputs = [\"schema.txt\"]\ninputs_sha256 = \"{inputs}\"\noutputs = [\"src/leaf.mkt\"]\n", manifest("leaf", &[]))
    };
    fs::write(
        leaf.join("Kamotsu.toml"),
        generator_manifest(&"0".repeat(64)),
    )
    .unwrap();
    let plan = |path: &Path| ok(kamotsu(path, &["plan", "--release"]), "plan");
    let recipe = |p: &Value| {
        p["packages"]
            .as_array()
            .unwrap()
            .iter()
            .find(|package| package["name"] == "leaf")
            .unwrap()["generator"]
            .clone()
    };
    let first = plan(&root);
    assert_eq!(recipe(&first)["actual_tool_sha256"], tool_digest);
    fs::write(leaf.join("schema.txt"), b"b\n").unwrap();
    let second = plan(&root);
    assert_ne!(first["plan_digest"], second["plan_digest"]);
    assert_ne!(
        recipe(&first)["actual_inputs_sha256"],
        recipe(&second)["actual_inputs_sha256"]
    );
    fs::write(
        leaf.join("Kamotsu.toml"),
        generator_manifest(recipe(&second)["actual_inputs_sha256"].as_str().unwrap()),
    )
    .unwrap();
    let expected = recipe(&plan(&root));
    assert_eq!(expected["inputs_sha256"], expected["actual_inputs_sha256"]);
    // A generator on a transitive source library is compulsory for compilation.
    let refused = kamotsu(&root, &["check"]);
    assert_eq!(refused.code, 1, "{}", refused.summary());
    assert!(
        refused.summary().contains("generator for leaf"),
        "{}",
        refused.summary()
    );
    commit(&leaf);
    let catalog_path = repos.join("sources.toml");
    write_catalog(&catalog_path, &catalog(&repos, &["consumer", "leaf"]));
    let control = temp.path().join("control");
    fs::create_dir(&control).unwrap();
    ok(
        kamotsu(
            &control,
            &[
                "fetch",
                "--root",
                "consumer",
                "--catalog",
                catalog_path.to_str().unwrap(),
            ],
        ),
        "fetch",
    );
    fs::remove_dir_all(&repos).unwrap();
    assert_eq!(recipe(&plan(&control)), expected);
    let bundle = temp.path().join("exported");
    assert_eq!(
        kamotsu(&control, &["bundle", "export", bundle.to_str().unwrap()]).code,
        0
    );
    let checked = kamotsu(&control, &["bundle", "verify", bundle.to_str().unwrap()]);
    assert_eq!(checked.code, 1, "{}", checked.summary());
    assert!(
        checked.summary().contains("generator for leaf"),
        "{}",
        checked.summary()
    );
}

#[test]
fn pinned_release_reproduces_a_dependency_generator_after_relocation() {
    let tmp = Dir::new("generated-dependency-release");
    let upstream = tmp.path().join("catalog");
    let root = repository(&upstream, "consumer", &["out"]);
    let leaf = repository(&upstream, "out", &[]);
    let tool = include_bytes!("fixtures/generator/copy.wasm");
    let source = b"pub fn value() -> u8 { 12 }\n";
    let stale = b"pub fn value() -> u8 { 11 }\n";
    let output = leaf.join("src/out.mkt");
    fs::write(&output, stale).unwrap();
    fs::write(leaf.join("input.txt"), source).unwrap();
    fs::write(leaf.join("copy.wasm"), tool).unwrap();
    fs::write(leaf.join("src/out.spec.mkt"),
        "pub fn value() -> u8 ensures result == 12;\nexample value() == 12;\nexample value() != 11;\n").unwrap();
    let mut input_hash = Sha256::new();
    input_hash.update(b"kamotsu.generator.inputs.v1\0input.txt\0");
    input_hash.update(Sha256::digest(source));
    let inputs_digest = format!("{:x}", input_hash.finalize());
    let tool_digest = format!("{:x}", Sha256::digest(tool));
    fs::write(leaf.join("Kamotsu.toml"), format!(
        "{}\n[generator]\ntool = \"copy.wasm\"\ntool_sha256 = \"{tool_digest}\"\ninputs = [\"input.txt\"]\ninputs_sha256 = \"{inputs_digest}\"\noutputs = [\"src/out.mkt\"]\n",
        manifest("out", &[])
    )).unwrap();

    for args in [
        &["check"][..],
        &["build", "--release", "--native-proofs"][..],
    ] {
        let refused = common::kamotsu_without_lean(&root, args);
        assert_eq!(refused.code, 1, "{}", refused.summary());
        assert!(
            refused.summary().contains("src/out.mkt") && refused.summary().contains("differs"),
            "{}",
            refused.summary()
        );
        assert_eq!(fs::read(&output).unwrap(), stale);
    }
    assert!(!root.join("target/release").exists());
    let generated = kamotsu(&leaf, &["generate"]);
    assert_eq!(generated.code, 0, "{}", generated.summary());
    assert_eq!(fs::read(&output).unwrap(), source);
    let checked = common::kamotsu_without_lean(&root, &["check"]);
    assert_eq!(checked.code, 0, "{}", checked.summary());
    commit(&leaf);

    let descriptor = upstream.join("sources.toml");
    write_catalog(&descriptor, &catalog(&upstream, &["consumer", "out"]));
    let control = tmp.path().join("control");
    fs::create_dir(&control).unwrap();
    let fetch = ok(
        kamotsu(
            &control,
            &[
                "fetch",
                "--root",
                "consumer",
                "--catalog",
                descriptor.to_str().unwrap(),
            ],
        ),
        "fetch",
    );
    let lock = fetch["source_lock"].as_str().unwrap();
    let why = ok(kamotsu(&control, &["why", "out"]), "why");
    assert_eq!(why["paths"], serde_json::json!([["consumer", "out"]]));
    fs::remove_dir_all(upstream).unwrap();
    let release = ok(
        common::kamotsu_without_lean(&control, &["build", "--release", "--native-proofs"]),
        "release",
    );
    assert!(release["obligations"].as_u64().unwrap() > 0);
    assert_eq!(
        ok(
            common::kamotsu_without_lean(&control, &["build", "--release", "--locked"]),
            "release"
        ),
        release
    );
    let detached = tmp.path().join("detached");
    fs::rename(
        control.join("target/release").canonicalize().unwrap(),
        &detached,
    )
    .unwrap();
    fs::remove_dir_all(control).unwrap();
    let verifier = tmp.path().join("verifier");
    fs::create_dir(&verifier).unwrap();
    let receipt = ok(
        common::kamotsu_env(
            &verifier,
            &[
                "verify",
                detached.join("consumer.ofuda").to_str().unwrap(),
                detached.join("consumer").to_str().unwrap(),
                "--expect-source-lock",
                lock,
            ],
            &[
                ("PATH", verifier.to_str().unwrap()),
                ("ELAN_HOME", verifier.to_str().unwrap()),
            ],
        ),
        "verify",
    );
    assert_eq!(receipt["outcome"], "accepted");
}
