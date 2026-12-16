//! Read-only package discovery, dependency provenance, and agreement with compilation.

mod common;

use common::{kamotsu_without_lean, Dir, Run};
use serde_json::{json, Value};
use std::fs;
use std::path::{Path, PathBuf};

fn package(base: &Path, dir: &str, name: &str, module: Option<&str>, deps: &[(&str, &str)]) -> PathBuf {
    let root = base.join(dir);
    fs::create_dir_all(root.join("src")).unwrap();
    let mut manifest = format!(
        "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2027\"\n\n\
         [toolchain]\nmakoto = \"0.1.0\"\nproof_profile = \"makoto-linear/3\"\n"
    );
    if let Some(module) = module {
        manifest.push_str(&format!("\n[library]\nmodules = [\"{module}\"]\n"));
        fs::write(root.join(format!("src/{module}.mkt")), "").unwrap();
    } else {
        fs::write(root.join("src/main.mkt"), "fn main() {}\n").unwrap();
    }
    if !deps.is_empty() {
        manifest.push_str("\n[dependencies]\n");
        for (key, path) in deps {
            manifest.push_str(&format!("{key} = {{ path = \"{path}\" }}\n"));
        }
    }
    fs::write(root.join("Kamotsu.toml"), manifest).unwrap();
    root
}

fn diamond(base: &Path) -> PathBuf {
    package(base, "leaf", "leaf", Some("word"), &[]);
    for name in ["left", "right"] {
        package(base, name, name, Some(name), &[("leaf", "../leaf")]);
    }
    package(base, "app", "app", None, &[("right", "../right"), ("left", "../left")])
}

/// Each consumer selects a different checkout of a library with the same package/module name.
fn workspace(base: &Path) {
    for (root, leaf) in [("first", "left"), ("second", "right")] {
        let lib = package(base, leaf, "words", Some("words"), &[]);
        fs::write(lib.join("src/words.mkt"), format!("// {leaf} implementation\n")).unwrap();
        package(base, root, root, Some(root), &[("words", &format!("../{leaf}"))]);
    }
    fs::write(base.join("second/Kotowari.toml"), "[specification]\npositive_examples = 3\n").unwrap();
    fs::write(base.join("Kamotsu.workspace.toml"), "[workspace]\nmembers = [\"first\", \"second\"]\n").unwrap();
}

fn plans(run: &Run) -> Vec<&Value> {
    assert_eq!(run.code, 0, "{}", run.summary());
    run.messages.iter().filter(|r| r["kind"] == "plan").collect()
}

#[test]
fn workspace_builds_keep_independent_inputs_and_plan_digests() {
    let tmp = Dir::new("workspace-plans");
    workspace(tmp.path());
    let standalone = inspect(&tmp.path().join("first"), &["plan"], "plan");
    let all = kamotsu_without_lean(tmp.path(), &["plan", "--workspace"]);
    let grouped = plans(&all);
    assert_eq!(grouped.len(), 2);
    assert_eq!(grouped[0], &standalone);
    let leaf = |v: &Value| v["packages"].as_array().unwrap().iter()
        .find(|p| p["name"] == "words").unwrap()["source_digest"].clone();
    assert_ne!(leaf(grouped[0]), leaf(grouped[1]));
    let selected = kamotsu_without_lean(tmp.path(), &["plan", "--workspace", "--member", "second"]);
    assert_eq!(plans(&selected), vec![grouped[1]]);

    let built = kamotsu_without_lean(tmp.path(), &["build", "--workspace"]);
    assert_eq!(built.code, 0, "{}", built.summary());
    for plan in &grouped {
        let root = plan["root"].as_str().unwrap();
        let history = inspect(&tmp.path().join(root), &["why", "--rebuild", "check"], "rebuild");
        assert_eq!(history["root"], root);
        assert_eq!(history["plan_digest"], plan["plan_digest"]);
    }
    assert!(!tmp.path().join("Kamotsu.lock").exists());
    assert!(!tmp.path().join("target").exists());

    let release_plans = kamotsu_without_lean(tmp.path(), &["plan", "--workspace", "--release"]);
    let releases = kamotsu_without_lean(tmp.path(), &["build", "--workspace", "--release", "--unreviewed"]);
    assert_eq!(releases.code, 0, "{}", releases.summary());
    for plan in plans(&release_plans) {
        let name = plan["root"].as_str().unwrap();
        let member = tmp.path().join(name);
        assert!(member.join("Kamotsu.lock").is_file());
        assert!(member.join(format!("target/release/{name}.ofuda")).is_file());
        let history = inspect(&member, &["why", "--rebuild", "publish"], "rebuild");
        assert_eq!(history["plan_digest"], plan["plan_digest"]);
    }
    assert!(!tmp.path().join("Kamotsu.lock").exists());
    assert!(!tmp.path().join("target").exists());

    let moved = tmp.path().join("relocated");
    workspace(&moved);
    let relocated = inspect(&moved.join("first"), &["plan"], "plan");
    assert_eq!(relocated["plan_digest"], standalone["plan_digest"]);
    fs::write(tmp.path().join("right/src/words.mkt"), "// another implementation\n").unwrap();
    let updated = kamotsu_without_lean(tmp.path(), &["plan", "--workspace"]);
    let changed = plans(&updated);
    assert_eq!(changed[0]["plan_digest"], grouped[0]["plan_digest"]);
    assert_ne!(changed[1]["plan_digest"], grouped[1]["plan_digest"]);
}

#[test]
fn workspace_validates_selection_and_continues_after_a_member_fails() {
    let tmp = Dir::new("workspace-failure");
    workspace(tmp.path());
    let unknown = kamotsu_without_lean(tmp.path(), &["build", "--workspace", "--member", "missing"]);
    assert_ne!(unknown.code, 0);
    assert!(unknown.record("workspace-member").is_none());
    let descriptor = tmp.path().join("Kamotsu.workspace.toml");
    let valid = fs::read(&descriptor).unwrap();
    fs::write(&descriptor, "[workspace]\nmembers = [\"missing\", \"second\"]\n").unwrap();
    let subset = kamotsu_without_lean(tmp.path(), &["plan", "--workspace", "--member", "second"]);
    assert_eq!(plans(&subset)[0]["root"], "second");
    let all = kamotsu_without_lean(tmp.path(), &["build", "--workspace"]);
    assert_ne!(all.code, 0);
    assert!(all.record("workspace-member").is_none());
    fs::write(&descriptor, "[workspace]\nmembers = [\"second\", \"./second\"]\n").unwrap();
    let duplicate = kamotsu_without_lean(tmp.path(), &["build", "--workspace"]);
    assert_ne!(duplicate.code, 0);
    assert!(duplicate.record("workspace-member").is_none());

    fs::write(descriptor, valid).unwrap();
    fs::write(tmp.path().join("first/src/first.mkt"), "broken ! source").unwrap();
    let result = kamotsu_without_lean(tmp.path(), &["build", "--workspace"]);
    assert_ne!(result.code, 0);
    let statuses: Vec<_> = result.messages.iter()
        .filter(|r| r["kind"] == "workspace-member" && r["phase"] == "finish")
        .map(|r| (r["member"].as_str().unwrap(), r["exit_code"].as_i64().unwrap())).collect();
    assert_eq!(statuses, [("first", i64::from(result.code)), ("second", 0)]);
}

#[test]
fn release_plan_digest_binds_profile_and_locked_inputs() {
    let tmp = Dir::new("workspace-release-plan");
    let root = package(tmp.path(), "library", "library", Some("word"), &[]);
    let release = |flags: &[&str]| {
        let args = [&["plan", "--release"][..], flags].concat();
        inspect(&root, &args, "plan")["plan_digest"].clone()
    };
    assert_eq!(release(&[]), release(&["--native-proofs"]));
    assert_ne!(release(&[]), release(&["--lean-proofs"]));
    assert_ne!(release(&[]), inspect(&root, &["plan"], "plan")["plan_digest"]);
    let committed = fs::read(common::transfer().join("Kamotsu.lock")).unwrap();
    fs::write(root.join("Kamotsu.lock"), &committed).unwrap();
    let locked = release(&["--locked"]);
    let unlocked = release(&[]);
    // Both locks must remain canonical so they select the same proof profile.
    let mut changed = ofuda::Lock::parse(std::str::from_utf8(&committed).unwrap(), makoto_base::FileId(0)).unwrap();
    changed.toolchain.build = makoto_base::Digest([0; 32]);
    fs::write(root.join("Kamotsu.lock"), changed.to_text()).unwrap();
    assert_ne!(locked, release(&["--locked"]));
    assert_eq!(unlocked, release(&[]));
}

fn inspect(root: &Path, args: &[&str], kind: &str) -> Value {
    let run = kamotsu_without_lean(root, args);
    assert_eq!(run.code, 0, "{args:?}: {}", run.summary());
    run.record(kind).unwrap_or_else(|| panic!("missing {kind}: {}", run.summary())).clone()
}

#[test]
fn diamond_has_one_leaf_and_both_declarations() {
    let tmp = Dir::new("plan-diamond");
    let app = diamond(tmp.path());
    fs::write(tmp.path().join("leaf/Kotowari.toml"), "[specification]\npositive_examples = 3\n").unwrap();
    let plan = inspect(&app, &["plan"], "plan");
    assert_eq!(plan["root"], "app");
    assert_eq!(plan["operation"], "build");
    let mut names: Vec<_> = plan["packages"].as_array().unwrap().iter().map(|p| p["name"].as_str().unwrap()).collect();
    names.sort_unstable();
    assert_eq!(names, ["app", "leaf", "left", "right"]);
    let edges = plan["edges"].as_array().unwrap();
    let mut pairs: Vec<_> = edges.iter().map(|e| (e["from"].as_str().unwrap(), e["to"].as_str().unwrap())).collect();
    pairs.sort_unstable();
    assert_eq!(pairs, [("app", "left"), ("app", "right"), ("left", "leaf"), ("right", "leaf")]);
    for edge in edges {
        let parent = edge["from"].as_str().unwrap();
        let child = edge["to"].as_str().unwrap();
        let source = tmp.path().join(parent).join("Kamotsu.toml").canonicalize().unwrap();
        assert_eq!(edge["manifest"], source.to_str().unwrap());
        assert_eq!(edge["field"], format!("dependencies.{child}.path"));
        let manifest = fs::read_to_string(source).unwrap();
        let line = edge["line"].as_u64().unwrap() as usize - 1;
        assert!(manifest.lines().nth(line).unwrap().starts_with(&format!("{child} = ")), "{edge}");
        assert_eq!(edge["requested"], format!("../{child}"));
    }

    let why = inspect(&app, &["why", "leaf"], "why");
    let all = inspect(&app, &["why", "leaf", "--all-paths"], "why");
    assert_eq!(why["path_count"], 2);
    assert_eq!(why["paths"], all["paths"]);
    assert_eq!(all["paths"], json!([["app", "left", "leaf"], ["app", "right", "leaf"]]));
    assert_eq!(all["truncated"], false);
    let leaf = plan["packages"].as_array().unwrap().iter().find(|p| p["name"] == "leaf").unwrap();
    assert!(leaf["source_digest"].as_str().unwrap().starts_with("sha256:"));
    assert_eq!(leaf["policy"]["positive_examples"], 3);
    assert!(leaf["policy_origins"].as_array().unwrap().contains(&json!("Kotowari.toml")));
    assert_eq!(all["source_digest"], leaf["source_digest"]);
    let checked = kamotsu_without_lean(&app, &["check"]);
    assert_eq!(checked.code, 0, "{}", checked.summary());
}

#[test]
fn why_bounds_its_default_output_without_losing_paths() {
    let tmp = Dir::new("plan-many-paths");
    let base = tmp.path();
    let branches = [("a", "../a"), ("b", "../b"), ("c", "../c"), ("d", "../d"), ("e", "../e")];
    package(base, "leaf", "leaf", Some("word"), &[]);
    for (name, _) in branches {
        package(base, name, name, Some(name), &[("leaf", "../leaf")]);
    }
    let mut declarations = vec![("leaf", "../leaf")];
    declarations.extend(branches);
    let app = package(base, "app", "app", None, &declarations);
    let why = inspect(&app, &["why", "leaf"], "why");
    let all = inspect(&app, &["why", "leaf", "--all-paths"], "why");
    assert_eq!(why["path_count"], 6);
    assert_eq!(all["path_count"], 6);
    assert_eq!(why["truncated"], true);
    assert_eq!(all["truncated"], false);
    let expected: Vec<_> = std::iter::once(json!(["app", "leaf"]))
        .chain(branches.iter().map(|(name, _)| json!(["app", name, "leaf"])))
        .collect();
    let paths = all["paths"].as_array().unwrap();
    assert_eq!(paths.len(), expected.len());
    assert!(expected.iter().all(|path| paths.contains(path)));
    assert_eq!(why["paths"], json!(expected[..4]));
}

/// Each of two nodes at every level depends on both nodes below it, giving 2^levels paths.
fn layered_graph(base: &Path, levels: usize) -> PathBuf {
    package(base, "leaf", "leaf", Some("word"), &[]);
    let mut children = vec![("leaf".to_owned(), "../leaf".to_owned())];
    for level in (0..levels).rev() {
        let deps: Vec<_> = children.iter().map(|(name, path)| (name.as_str(), path.as_str())).collect();
        let parents = [format!("a{level}"), format!("b{level}")];
        for name in &parents {
            package(base, name, name, Some(name), &deps);
        }
        children = parents.into_iter().map(|name| (name.clone(), format!("../{name}"))).collect();
    }
    package(base, "app", "app", None, &[("a0", "../a0"), ("b0", "../b0")])
}

#[test]
fn why_streams_each_path_in_a_graph_with_repeated_diamonds() {
    let tmp = Dir::new("plan-stream");
    let app = layered_graph(tmp.path(), 8);
    let run = kamotsu_without_lean(&app, &["why", "leaf", "--all-paths"]);
    assert_eq!(run.code, 0, "{}", run.summary());
    let summary = run.record("why").unwrap();
    assert_eq!(summary["path_count"], 256);
    assert_eq!(summary["paths"], json!([]));
    assert_eq!(summary["streamed"], true);
    assert_eq!(summary["truncated"], false);
    let mut paths = std::collections::BTreeSet::new();
    for message in run.messages.iter().filter(|m| m["kind"] == "why-path") {
        let path = message["path"].as_array().unwrap();
        assert_eq!(path.len(), 10);
        assert_eq!(path[0], "app");
        for (level, name) in path[1..9].iter().enumerate() {
            assert!(name == &format!("a{level}") || name == &format!("b{level}"));
        }
        assert_eq!(path[9], "leaf");
        assert!(paths.insert(path.iter().map(|v| v.as_str().unwrap()).collect::<Vec<_>>()));
    }
    assert_eq!(paths.len(), 256);
}

#[test]
fn why_counts_more_than_u64_paths_without_enumerating_them() {
    use std::process::Command;
    use std::time::{Duration, Instant};

    let tmp = Dir::new("plan-large-count");
    let app = layered_graph(tmp.path(), 64);
    let output = tmp.path().join("why.jsonl");
    let mut child = Command::new(env!("CARGO_BIN_EXE_kamotsu"))
        .current_dir(app)
        .args(["--message-format", "json", "why", "leaf"])
        .stdout(fs::File::create(&output).unwrap())
        .spawn()
        .unwrap();
    // An exhaustive regression would take far longer than a CI job. Bound it explicitly.
    let deadline = Instant::now() + Duration::from_secs(30);
    loop {
        if let Some(status) = child.try_wait().unwrap() {
            assert!(status.success(), "{status}");
            break;
        }
        if Instant::now() >= deadline {
            child.kill().unwrap();
            child.wait().unwrap();
            panic!("default why did not finish a graph of 130 packages within 30 seconds");
        }
        std::thread::sleep(Duration::from_millis(25));
    }
    let records = fs::read_to_string(output).unwrap();
    let messages: Vec<Value> = records.lines().map(|line| serde_json::from_str(line).unwrap()).collect();
    let summary = messages.iter().find(|m| m["kind"] == "why").unwrap();
    assert_eq!(summary["path_count"], "18446744073709551616");
    assert_eq!(summary["paths"].as_array().unwrap().len(), 4);
    assert_eq!(summary["truncated"], true);
    assert_eq!(summary["streamed"], false);
    assert!(messages.iter().all(|m| m["kind"] != "why-path"));
}

#[test]
fn inspection_accepts_broken_source_without_proving_or_writing() {
    let tmp = Dir::new("plan-invalid-source");
    let app = diamond(tmp.path());
    let leaf = tmp.path().join("leaf");
    let original = inspect(&app, &["why", "leaf"], "why");
    fs::write(leaf.join("src/word.mkt"), "this is not Makoto source\n").unwrap();
    let lock = fs::read(common::transfer().join("Kamotsu.lock")).unwrap();
    fs::write(app.join("Kamotsu.lock"), &lock).unwrap();

    let plan = inspect(&app, &["plan", "--release"], "plan");
    assert_eq!(plan["operation"], "release");
    assert_eq!(plan["proof_profile"]["name"], "saniwa/0.1");
    assert_eq!(plan["proof_profile"]["origin"], "Kamotsu.lock");
    assert_eq!(plan["proof_profile"]["first"], "saniwa/0.1");
    assert_eq!(plan["recipe"]["status"], "unresolved");
    if let Some(target) = makoto_cgen::Target::native() {
        assert_eq!(plan["recipe"]["id"], target.recipe_id());
        assert_eq!(plan["recipe"]["target"], target.name());
    }
    let ordinary = inspect(&app, &["plan"], "plan");
    assert_eq!(ordinary["proof_profile"]["first"], "makoto-linear/3");
    assert_eq!(ordinary["proof_profile"]["fallback"], "saniwa/0.1");
    let library = inspect(&leaf, &["plan", "--release"], "plan");
    assert_eq!(library["recipe"]["status"], "not-applicable");
    let changed = inspect(&app, &["why", "leaf"], "why");
    assert_ne!(changed["source_digest"], original["source_digest"]);
    assert_eq!(fs::read(app.join("Kamotsu.lock")).unwrap(), lock);
    for name in ["app", "left", "right", "leaf"] {
        assert!(!tmp.path().join(name).join("target").exists(), "{name}/target was created");
    }
    let checked = kamotsu_without_lean(&app, &["check"]);
    assert_eq!(checked.code, 1, "{}", checked.summary());
    assert!(!checked.errors().is_empty(), "{}", checked.summary());
}

fn graph_error(root: &Path, code: &str, words: &[&str]) {
    let diagnostics = |run: Run| {
        assert_eq!(run.code, 1, "{}", run.summary());
        assert!(run.has_error(code), "{}", run.summary());
        let messages = run.messages_of(code).join("\n");
        for word in words {
            assert!(messages.contains(word), "missing {word:?} in {messages}");
        }
        run.messages.into_iter().filter(|m| m["kind"] == "diagnostic" && m["code"] == code).collect::<Vec<_>>()
    };
    let plan = diagnostics(kamotsu_without_lean(root, &["plan"]));
    assert_eq!(plan, diagnostics(kamotsu_without_lean(root, &["why", "leaf"])));
    assert_eq!(plan, diagnostics(kamotsu_without_lean(root, &["check"])));
}

#[test]
fn structural_errors_match_the_compiler() {
    let tmp = Dir::new("plan-conflicts");
    let base = tmp.path();
    let app = diamond(base);
    package(base, "right", "right", Some("right"), &[("leaf", "../missing")]);
    graph_error(&app, "K0003", &["app -> right -> leaf", "right/Kamotsu.toml:", "../missing"]);

    package(base, "right", "right", Some("right"), &[("leaf", "../leaf")]);
    package(base, "leaf", "leaf", Some("word"), &[("left", "../left")]);
    graph_error(&app, "K0003", &["cycle", "app -> left -> leaf -> left", "leaf/Kamotsu.toml:"]);

    package(base, "leaf", "leaf", Some("word"), &[]);
    package(base, "another_leaf", "leaf", Some("word"), &[]);
    package(base, "right", "right", Some("right"), &[("leaf", "../another_leaf")]);
    graph_error(&app, "K0003", &["app -> left -> leaf", "app -> right -> leaf", "../another_leaf"]);

    package(base, "right", "right", Some("right"), &[("other", "../other")]);
    package(base, "other", "other", Some("word"), &[]);
    graph_error(&app, "K0003", &["word", "app -> left -> leaf", "app -> right -> other"]);

    package(base, "right", "right", Some("right"), &[("capital", "../capital")]);
    package(base, "capital", "capital", Some("Word"), &[]);
    graph_error(&app, ofuda::codes::CASE_COLLISION, &["src/word.mkt", "src/Word.mkt", "app -> right -> capital"]);
}

#[test]
fn unknown_packages_and_invalid_options_fail_at_the_cli() {
    let tmp = Dir::new("plan-cli");
    let app = diamond(tmp.path());
    let unknown = kamotsu_without_lean(&app, &["why", "absent"]);
    assert_eq!(unknown.code, 1, "{}", unknown.summary());
    assert!(unknown.messages_of("K0005").iter().any(|m| m.contains("absent")), "{}", unknown.summary());
    let human = std::process::Command::new(env!("CARGO_BIN_EXE_kamotsu"))
        .current_dir(&app)
        .args(["why", "leaf", "--all-paths"])
        .output()
        .unwrap();
    assert!(human.status.success());
    let stdout = String::from_utf8(human.stdout).unwrap();
    for declaration in ["dependencies.left.path", "dependencies.right.path", "dependencies.leaf.path"] {
        assert!(stdout.contains(declaration), "{stdout}");
    }
    for args in [&["plan", "--all-paths"][..], &["why"], &["why", "leaf", "--release"]] {
        let run = kamotsu_without_lean(&app, args);
        assert_eq!(run.code, 2, "{args:?}: {}", run.summary());
    }
}
