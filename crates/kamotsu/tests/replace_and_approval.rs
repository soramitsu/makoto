//! Local replacements (`--replace`), plan approval (`--expect-plan`) and plan identity
//! under a hostile host environment. Every refusal is checked to happen before the front
//! end, any generator, proof search or native compile.

mod common;

use common::{kamotsu, kamotsu_without_lean, require_native_tools, Dir, Run};
use serde_json::Value;
use sha2::{Digest as _, Sha256};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const LEAF: &str = "pub fn value() -> u8 { 12 }\n";
const LEAF_SPEC: &str = "pub fn value() -> u8 ensures result == 12;\nexample value() == 12;\nexample value() != 11;\n";

fn manifest(name: &str, version: &str, module: Option<&str>, profile: &str, deps: &[(&str, &str)]) -> String {
    let mut text = format!(
        "[package]\nname = \"{name}\"\nversion = \"{version}\"\nedition = \"2027\"\n\n\
         [toolchain]\nmakoto = \"0.1.0\"\nproof_profile = \"{profile}\"\n"
    );
    if let Some(module) = module {
        text.push_str(&format!("\n[library]\nmodules = [\"{module}\"]\n"));
    }
    if !deps.is_empty() {
        text.push_str("\n[dependencies]\n");
        for (key, path) in deps {
            text.push_str(&format!("{key} = {{ path = \"{path}\" }}\n"));
        }
    }
    text
}

/// A linear-profile package. A library module named `word` holds a proved function.
fn package(base: &Path, dir: &str, name: &str, module: Option<&str>, deps: &[(&str, &str)]) -> PathBuf {
    let root = base.join(dir);
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(root.join("Kamotsu.toml"), manifest(name, "0.1.0", module, "makoto-linear/3", deps)).unwrap();
    match module {
        Some("word") => {
            fs::write(root.join("src/word.mkt"), LEAF).unwrap();
            fs::write(root.join("src/word.spec.mkt"), LEAF_SPEC).unwrap();
        }
        Some(module) => fs::write(root.join(format!("src/{module}.mkt")), "").unwrap(),
        None => fs::write(root.join("src/main.mkt"), "fn main() {}\n").unwrap(),
    }
    root
}

/// `app → left → leaf` and `app → right → leaf`. `binary` selects a binary root.
fn diamond(base: &Path, binary: bool) -> PathBuf {
    package(base, "leaf", "leaf", Some("word"), &[]);
    for name in ["left", "right"] {
        package(base, name, name, Some(name), &[("leaf", "../leaf")]);
    }
    let module = (!binary).then_some("app");
    package(base, "app", "app", module, &[("right", "../right"), ("left", "../left")])
}

fn ok(run: Run, kind: &str) -> Value {
    assert_eq!(run.code, 0, "{}", run.summary());
    run.record(kind).unwrap_or_else(|| panic!("no `{kind}` record\n{}", run.summary())).clone()
}

fn plan(root: &Path, args: &[&str]) -> Value {
    let mut all = vec!["plan"];
    all.extend_from_slice(args);
    ok(kamotsu_without_lean(root, &all), "plan")
}

/// The approval digest `plan` printed for `command`.
fn approval(plan: &Value, command: &str) -> String {
    plan["approvals"]
        .as_array()
        .unwrap()
        .iter()
        .find(|class| class["commands"].as_array().unwrap().iter().any(|c| c == command))
        .and_then(|class| class["approval_digest"].as_str())
        .unwrap_or_else(|| panic!("no approval digest for `{command}` in {plan}"))
        .to_owned()
}

fn source_of<'a>(plan: &'a Value, package: &str) -> &'a str {
    plan["packages"]
        .as_array()
        .unwrap()
        .iter()
        .find(|p| p["name"] == package)
        .unwrap()["source_digest"]
        .as_str()
        .unwrap()
}

/// Run kamotsu with human output from `root` and return standard output.
fn human(root: &Path, args: &[&str]) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_kamotsu"))
        .current_dir(root)
        .env("ELAN_HOME", root.join("absent-elan"))
        .env("KAMOTSU_EVIDENCE_CACHE", "off")
        .args(args)
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).unwrap()
}

/// The command stopped before compiling anything: no front end, generator, proof search,
/// replay or native compile ran.
fn assert_nothing_built(run: &Run) {
    let summary = run.summary();
    let statuses: Vec<&str> = run
        .messages
        .iter()
        .filter(|m| m["kind"] == "status")
        .filter_map(|m| m["message"].as_str())
        .collect();
    assert!(
        !statuses.iter().any(|s| s.contains("front end checked") || s.contains("native witnesses") || s.contains("native code generated")),
        "work ran: {statuses:?}"
    );
    assert!(run.record("witness-cache").is_none(), "{summary}");
    assert!(!summary.contains("generator for"), "a generator ran: {summary}");
}

fn refused(run: &Run, code: &str) {
    assert_eq!(run.code, 1, "{}", run.summary());
    assert!(run.has_error(code), "{}", run.summary());
    assert_nothing_built(run);
}

/// The message and notes of every diagnostic with this code.
fn mentions(run: &Run, code: &str, words: &[&str]) {
    let text: String = run
        .messages
        .iter()
        .filter(|m| m["kind"] == "diagnostic" && m["code"] == code)
        .flat_map(|m| {
            let notes = m["notes"].as_array().cloned().unwrap_or_default();
            std::iter::once(m["message"].clone()).chain(notes)
        })
        .filter_map(|v| v.as_str().map(str::to_owned))
        .collect::<Vec<_>>()
        .join("\n");
    for word in words {
        assert!(text.contains(word), "`{word}` missing from {code}: {text}");
    }
}

/// Change one byte and restore the modification time, so only content can reveal it.
fn edit_one_byte(path: &Path, from: u8, to: u8) {
    let modified = fs::metadata(path).unwrap().modified().unwrap();
    let mut bytes = fs::read(path).unwrap();
    let at = bytes.iter().position(|b| *b == from).expect("byte to edit");
    bytes[at] = to;
    fs::write(path, bytes).unwrap();
    fs::File::options().write(true).open(path).unwrap().set_modified(modified).unwrap();
    assert_eq!(fs::metadata(path).unwrap().modified().unwrap(), modified);
}

#[test]
fn diamond_replacement_is_selected_on_every_declaration() {
    let tmp = Dir::new("replace-diamond");
    let app = diamond(tmp.path(), false);
    let alt = package(tmp.path(), "alt/leaf", "leaf", Some("word"), &[]);
    fs::write(alt.join("src/word.mkt"), "pub fn value() -> u8 { 13 }\n").unwrap();
    fs::write(alt.join("src/word.spec.mkt"), LEAF_SPEC.replace("12", "13").replace("!= 11", "!= 12")).unwrap();
    let same = package(tmp.path(), "same/leaf", "leaf", Some("word"), &[]);

    let base = plan(&app, &[]);
    // The replacement path is resolved against the invocation directory (the root here).
    let replaced = plan(&app, &["--replace", "leaf=../alt/leaf"]);
    let old = source_of(&base, "leaf");
    let new = source_of(&replaced, "leaf");
    assert_ne!(old, new);
    let record = &replaced["replacements"][0];
    assert_eq!(record["package"], "leaf");
    assert_eq!(record["old_source_digest"], old);
    assert_eq!(record["new_source_digest"], new);
    assert_eq!(record["directory"], alt.canonicalize().unwrap().display().to_string());
    let declarations = record["declarations"].as_array().unwrap();
    assert_eq!(declarations.len(), 2);
    let mut from: Vec<_> = declarations.iter().map(|d| d["from"].as_str().unwrap()).collect();
    from.sort_unstable();
    assert_eq!(from, ["left", "right"]);
    for declaration in declarations {
        assert_eq!(declaration["selected_source"], new);
        assert_eq!(declaration["replaced"], true);
        assert_eq!(declaration["field"], "dependencies.leaf.path");
    }
    let incoming: Vec<_> = replaced["edges"].as_array().unwrap().iter().filter(|e| e["to"] == "leaf").collect();
    assert_eq!(incoming.len(), 2);
    assert!(incoming.iter().all(|e| e["selected_source"] == new));
    assert_ne!(base["plan_digest"], replaced["plan_digest"]);
    assert_ne!(approval(&base, "check"), approval(&replaced, "check"));

    // Identical bytes still give a different plan: the replacement itself is bound.
    let identical = plan(&app, &["--replace", &format!("leaf={}", same.display())]);
    assert_eq!(source_of(&identical, "leaf"), old);
    assert_eq!(identical["replacements"][0]["old_source_digest"], identical["replacements"][0]["new_source_digest"]);
    assert_ne!(identical["plan_digest"], base["plan_digest"]);

    let why = ok(kamotsu_without_lean(&app, &["why", "leaf", "--all-paths", "--replace", "leaf=../alt/leaf"]), "why");
    assert_eq!(why["source_digest"], new);
    assert_eq!(why["replaced"], true);
    assert_eq!(why["path_count"], 2);
    assert_eq!(why["replacements"][0]["declarations"].as_array().unwrap().len(), 2);
    let text = human(&app, &["why", "leaf", "--all-paths", "--replace", "leaf=../alt/leaf"]);
    let paths: Vec<_> = text.lines().filter(|l| l.starts_with("  app → ") && !l.contains("Kamotsu.toml")).collect();
    assert_eq!(paths.len(), 2, "{text}");
    assert!(paths.iter().all(|p| p.ends_with("[replaced: leaf]")), "{text}");
    assert!(text.contains(&format!("old source  {old}")) && text.contains(&format!("new source  {new}")), "{text}");

    // The replaced graph compiles with the replacement and leaves no lock behind.
    let checked = kamotsu_without_lean(&app, &["check", "--replace", "leaf=../alt/leaf"]);
    assert_eq!(checked.code, 0, "{}", checked.summary());
    assert!(!app.join("Kamotsu.lock").exists());

    // A replacement reachable only through another replacement displaces nothing.
    let extra_left = package(tmp.path(), "alt/left", "left", Some("left"), &[("extra", "../extra")]);
    package(tmp.path(), "alt/extra", "extra", Some("extra"), &[]);
    let through = plan(&app, &["--replace", &format!("left={}", extra_left.display())]);
    assert!(through["packages"].as_array().unwrap().iter().any(|p| p["name"] == "extra"));
    let absent = plan(&app, &["--replace", "left=../alt/left", "--replace", "extra=../alt/extra"]);
    let extra = absent["replacements"].as_array().unwrap().iter().find(|r| r["package"] == "extra").unwrap();
    assert_eq!(extra["old_source_digest"], Value::Null);
    assert_eq!(extra["old_version"], Value::Null);
    assert_ne!(absent["plan_digest"], through["plan_digest"]);
}

#[test]
fn replacements_are_checked_on_the_final_graph() {
    let tmp = Dir::new("replace-refusals");
    let app = diamond(tmp.path(), false);
    let alt = package(tmp.path(), "alt/leaf", "leaf", Some("word"), &[]);
    package(tmp.path(), "stray", "stray", Some("stray"), &[]);
    package(tmp.path(), "binary/leaf", "leaf", None, &[]);
    let newer = package(tmp.path(), "newer/leaf", "leaf", Some("word"), &[]);
    let text = fs::read_to_string(newer.join("Kamotsu.toml")).unwrap();
    // A toolchain this build does not build (it builds 0.1.0 and 0.2.0).
    fs::write(newer.join("Kamotsu.toml"), text.replace("makoto = \"0.1.0\"", "makoto = \"0.3.0\"")).unwrap();
    for name in ["left", "right"] {
        package(tmp.path(), &format!("bare/{name}"), name, Some(name), &[]);
    }
    let attempt = |args: &[&str]| {
        let mut all = vec!["check"];
        all.extend_from_slice(args);
        kamotsu_without_lean(&app, &all)
    };

    let wrong = attempt(&["--replace", "leaf=../right"]);
    refused(&wrong, "K0006");
    mentions(&wrong, "K0006", &["holds package `right`, not `leaf`", "[package].name = \"right\""]);
    let binary = attempt(&["--replace", "leaf=../binary/leaf"]);
    refused(&binary, "K0006");
    mentions(&binary, "K0006", &["not a source library"]);
    let toolchain = attempt(&["--replace", "leaf=../newer/leaf"]);
    // Reading the replacement already applies the toolchain check of every manifest.
    refused(&toolchain, "O0101");
    mentions(&toolchain, "O0101", &["0.3.0", "while reading the replacement for `leaf`"]);
    let unused = attempt(&["--replace", "stray=../stray"]);
    refused(&unused, "K0006");
    mentions(&unused, "K0006", &["--replace stray=", "is unused"]);
    let root = attempt(&["--replace", "app=../alt/leaf"]);
    refused(&root, "K0006");
    mentions(&root, "K0006", &["root of this build"]);
    let twice = attempt(&["--replace", "leaf=../alt/leaf", "--replace", "leaf=../leaf"]);
    refused(&twice, "K0006");
    mentions(&twice, "K0006", &["more than once"]);
    // Both consumers of leaf are replaced by libraries without dependencies, so leaf is
    // unreachable in the final graph: the replacement is unused even though the
    // unreplaced graph contains leaf.
    let pruned = attempt(&[
        "--replace", "left=../bare/left", "--replace", "right=../bare/right", "--replace",
        &format!("leaf={}", alt.display()),
    ]);
    refused(&pruned, "K0006");
    mentions(&pruned, "K0006", &["--replace leaf=", "is unused"]);
    // Replacing only one consumer keeps leaf reachable through the other.
    let kept = plan(&app, &["--replace", "left=../bare/left", "--replace", "leaf=../alt/leaf"]);
    assert_eq!(kept["replacements"].as_array().unwrap().len(), 2);
    let leaf = kept["replacements"].as_array().unwrap().iter().find(|r| r["package"] == "leaf").unwrap();
    assert_eq!(leaf["declarations"].as_array().unwrap().len(), 1);

    let workspace = kamotsu_without_lean(&app, &["plan", "--workspace", "--replace", "leaf=../alt/leaf"]);
    assert_eq!(workspace.code, 2, "{}", workspace.summary());
}

#[test]
fn replaced_plans_are_never_released_locked_or_acquired() {
    let tmp = Dir::new("replace-never-published");
    let app = diamond(tmp.path(), false);
    package(tmp.path(), "alt/leaf", "leaf", Some("word"), &[]);
    let replace = ["--replace", "leaf=../alt/leaf"];
    for command in [
        vec!["build", "--release", "--unreviewed"],
        vec!["prove"],
        vec!["update", "leaf", "--catalog", "sources.toml", "--preview"],
        vec!["fetch"],
        vec!["bundle", "export", "out"],
    ] {
        let mut args = command.clone();
        args.extend_from_slice(&replace);
        let run = kamotsu_without_lean(&app, &args);
        assert_eq!(run.code, 2, "{command:?}: {}", run.summary());
        assert!(run.stderr.contains("K0006") && run.stderr.contains("never"), "{command:?}: {}", run.stderr);
    }
    let rebuild = kamotsu_without_lean(&app, &["why", "--rebuild", "check", "--replace", "leaf=../alt/leaf"]);
    assert_eq!(rebuild.code, 2, "{}", rebuild.summary());
    assert!(!app.join("Kamotsu.lock").exists());
    assert!(!app.join("target/release").exists());
}

// ---- pinned roots ----------------------------------------------------------------------

fn git(dir: &Path, args: &[&str]) -> String {
    let result = Command::new("git")
        .current_dir(dir)
        .args(["-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null", "-c", "user.name=Test", "-c", "user.email=test@example.invalid"])
        .args(args)
        .output()
        .unwrap();
    assert!(result.status.success(), "git {args:?}: {}", String::from_utf8_lossy(&result.stderr));
    String::from_utf8(result.stdout).unwrap().trim_end().to_string()
}

fn registry_manifest(name: &str, version: &str, deps: &[(&str, &str)]) -> String {
    let mut text = format!(
        "[package]\nname = \"{name}\"\nversion = \"{version}\"\nedition = \"2027\"\n[toolchain]\nmakoto = \"0.1.0\"\n[library]\nmodules = [\"{name}\"]\n[dependencies]\n"
    );
    for (dep, requirement) in deps {
        text.push_str(&format!("{dep} = {{ registry = \"example\", version = \"{requirement}\" }}\n"));
    }
    text
}

/// Commit a version to the local checkout and return its index entry.
fn publish(repos: &Path, name: &str, version: &str, deps: &[(&str, &str)]) -> String {
    let dir = repos.join(name);
    if !dir.exists() {
        fs::create_dir_all(dir.join("src")).unwrap();
        git(&dir, &["init", "--quiet", "--object-format=sha1"]);
        git(&dir, &["remote", "add", "origin", &format!("https://github.com/example/{name}.git")]);
    }
    fs::write(dir.join("Kamotsu.toml"), registry_manifest(name, version, deps)).unwrap();
    let source = if name == "leaf" { LEAF.to_owned() } else { String::new() };
    fs::write(dir.join(format!("src/{name}.mkt")), source).unwrap();
    if name == "leaf" {
        fs::write(dir.join("src/leaf.spec.mkt"), LEAF_SPEC).unwrap();
    }
    git(&dir, &["add", "--all"]);
    git(&dir, &["commit", "--quiet", "-m", "fixture"]);
    let mut hash = Sha256::new();
    for line in git(&dir, &["ls-files", "--stage"]).lines() {
        let (meta, file) = line.split_once('\t').unwrap();
        let (mode, _) = meta.split_once(' ').unwrap();
        hash.update(mode);
        hash.update(b" ");
        hash.update(file);
        hash.update(b"\0");
        hash.update(Sha256::digest(fs::read(dir.join(file)).unwrap()));
    }
    let revision = git(&dir, &["rev-parse", "HEAD"]);
    format!(
        "name = \"{name}\"\nversion = \"{version}\"\nurl = \"https://github.com/example/{name}.git\"\nrevision = \"{revision}\"\nsha256 = \"{:x}\"\n",
        hash.finalize()
    )
}

/// A local (unpublished) checkout used as a replacement.
fn local(base: &Path, dir: &str, name: &str, version: &str, deps: &[(&str, &str)]) -> PathBuf {
    let root = base.join(dir);
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(root.join("Kamotsu.toml"), registry_manifest(name, version, deps)).unwrap();
    let source = if name == "leaf" { LEAF.replace("12", "12 ") } else { String::new() };
    fs::write(root.join(format!("src/{name}.mkt")), source).unwrap();
    if name == "leaf" {
        fs::write(root.join("src/leaf.spec.mkt"), LEAF_SPEC).unwrap();
    }
    root
}

fn files(dir: &Path) -> BTreeMap<String, Vec<u8>> {
    ["Kamotsu.lock", "Kamotsu.sources.lock"]
        .into_iter()
        .map(|name| (name.to_owned(), fs::read(dir.join(name)).unwrap_or_default()))
        .collect()
}

#[test]
fn pinned_root_replacements_use_only_locked_pins() {
    let tmp = Dir::new("replace-pinned");
    let repos = tmp.path().join("upstream");
    fs::create_dir(&repos).unwrap();
    let entries = vec![
        publish(&repos, "root", "1.0.0", &[("left", "*"), ("right", "^1")]),
        publish(&repos, "left", "1.0.0", &[("leaf", "^1")]),
        publish(&repos, "right", "1.0.0", &[("leaf", ">=1.2, <2")]),
        publish(&repos, "leaf", "1.2.0", &[]),
    ];
    let index = repos.join("index.toml");
    let mut text = String::from("format = 1\nregistry = \"example\"\n");
    for entry in &entries {
        text.push_str("\n[[packages]]\n");
        text.push_str(entry);
    }
    fs::write(&index, text).unwrap();
    let control = tmp.path().join("control");
    fs::create_dir(&control).unwrap();
    let digest = ok(kamotsu(&control, &["registry", "digest", index.to_str().unwrap()]), "registry-index")["index_digest"]
        .as_str()
        .unwrap()
        .to_owned();
    ok(
        kamotsu(&control, &["fetch", "--root", "root", "--version", "^1", "--index", index.to_str().unwrap(), "--expect-index", &digest]),
        "fetch",
    );
    let base = plan(&control, &[]);

    // Every incoming requirement must admit the replacement version.
    let major = local(tmp.path(), "local/leaf-2", "leaf", "2.0.0", &[]);
    let run = kamotsu_without_lean(&control, &["plan", "--replace", &format!("leaf={}", major.display())]);
    assert_eq!(run.code, 1, "{}", run.summary());
    mentions(&run, "K0006", &["dependencies.leaf.version", "\"^1\"", "\">=1.2, <2\"", "the replacement leaf 2.0.0"]);

    let minor = local(tmp.path(), "local/leaf-1.5", "leaf", "1.5.0", &[]);
    let replaced = plan(&control, &["--replace", &format!("leaf={}", minor.display())]);
    let record = &replaced["replacements"][0];
    assert_eq!(record["old_version"], "1.2.0");
    assert_eq!(record["new_version"], "1.5.0");
    assert_eq!(record["old_source_digest"], source_of(&base, "leaf"));
    assert!(record["replaced_pin"]["url"].as_str().unwrap().contains("example/leaf"));
    assert_eq!(record["declarations"].as_array().unwrap().len(), 2);
    assert_ne!(replaced["plan_digest"], base["plan_digest"]);
    assert_eq!(replaced["source_lock"], base["source_lock"]);

    // A replacement may not add a package the source lock does not pin.
    let adds = local(tmp.path(), "local/right-extra", "right", "1.0.0", &[("leaf", "^1"), ("extra", "^1")]);
    let run = kamotsu_without_lean(&control, &["check", "--replace", &format!("right={}", adds.display())]);
    refused(&run, "K0006");
    mentions(&run, "K0006", &["dependencies.extra.version", "does not pin", "nothing is acquired"]);
    // Nor require a version other than the locked one.
    let wants = local(tmp.path(), "local/right-2", "right", "1.0.0", &[("leaf", "^2")]);
    let run = kamotsu_without_lean(&control, &["check", "--replace", &format!("right={}", wants.display())]);
    refused(&run, "K0006");
    mentions(&run, "K0006", &["dependencies.leaf.version", "\"^2\"", "leaf 1.2.0, the version Kamotsu.sources.lock selects"]);

    // A path declared by a replacement must select the catalog directory of the package
    // it names, as every pinned package's path does. The lock pins `leaf`, so resolving
    // these declarations by name alone would accept each of them.
    let path_only = |dir: &str, path: &str| {
        let root = local(tmp.path(), dir, "right", "1.0.0", &[]);
        let manifest = format!("{}leaf = {{ path = \"{path}\" }}\n", registry_manifest("right", "1.0.0", &[]));
        fs::write(root.join("Kamotsu.toml"), manifest).unwrap();
        root
    };
    for (dir, path, reason) in [
        ("local/right-bar", "../bar", "path selects `bar`, expected sibling `leaf`"),
        ("local/right-nested", "../vendor/leaf", "path selects `vendor/leaf`, expected sibling `leaf`"),
        ("local/right-above", "../../leaf", "path leaves the source catalog"),
    ] {
        let stray = path_only(dir, path);
        for command in ["plan", "check"] {
            let run = kamotsu_without_lean(&control, &[command, "--replace", &format!("right={}", stray.display())]);
            refused(&run, "K0006");
            let declared = format!("{}:", stray.canonicalize().unwrap().join("Kamotsu.toml").display());
            mentions(&run, "K0006", &["pinned root `root`", &declared, &format!("dependencies.leaf.path = \"{path}\""), reason]);
        }
    }
    let sibling = path_only("local/right-sibling", "../leaf");
    let replaced = plan(&control, &["--replace", &format!("right={}", sibling.display())]);
    assert_eq!(replaced["replacements"][0]["package"], "right");
    assert_eq!(source_of(&replaced, "leaf"), source_of(&base, "leaf"));

    // A replaced check or build writes neither lock, and the next ordinary build still
    // compares with the last ordinary success.
    let proved = kamotsu_without_lean(&control, &["prove", "--native-proofs"]);
    assert_eq!(proved.code, 0, "{}", proved.summary());
    let locks = files(&control);
    assert!(!locks["Kamotsu.lock"].is_empty() && !locks["Kamotsu.sources.lock"].is_empty());
    let replace = format!("leaf={}", minor.display());
    let built = kamotsu_without_lean(&control, &["build"]);
    assert_eq!(built.code, 0, "{}", built.summary());
    let checked = kamotsu_without_lean(&control, &["check", "--replace", &replace]);
    assert_eq!(checked.code, 0, "{}", checked.summary());
    let rebuilt = kamotsu_without_lean(&control, &["build", "--replace", &replace]);
    assert_eq!(rebuilt.code, 0, "{}", rebuilt.summary());
    assert_eq!(files(&control), locks);
    let history = ok(kamotsu_without_lean(&control, &["why", "--rebuild", "check"]), "rebuild");
    assert_eq!(history["replaced"][0], format!("leaf={}", minor.canonicalize().unwrap().display()));
    assert!(history["changes"].as_array().unwrap().iter().any(|c| c["input"].as_str().unwrap().starts_with("dependencies/leaf/")));
    let ordinary = kamotsu_without_lean(&control, &["build"]);
    assert_eq!(ordinary.code, 0, "{}", ordinary.summary());
    let history = ok(kamotsu_without_lean(&control, &["why", "--rebuild", "check"]), "rebuild");
    assert_eq!(history["replaced"], Value::Array(vec![]));
    assert_eq!(history["has_baseline"], true);
    assert_eq!(history["changes"], Value::Array(vec![]), "{history}");
    assert_eq!(history["plan_digest"], base["plan_digest"]);
    assert_eq!(files(&control), locks);
}

// ---- plan approval ---------------------------------------------------------------------

/// A library root that depends on a library whose generator is not valid Wasm: compiling
/// the root runs the generator and fails, so a run that reaches it is visible.
fn generator_root(base: &Path) -> PathBuf {
    let root = package(base, "consumer", "consumer", Some("consumer"), &[("gen", "../gen")]);
    let lib = package(base, "gen", "gen", Some("gen"), &[]);
    fs::create_dir(lib.join("tools")).unwrap();
    let tool = b"an invalid Wasm module";
    fs::write(lib.join("tools/gen.wasm"), tool).unwrap();
    fs::write(lib.join("schema.txt"), b"a\n").unwrap();
    let manifest = |inputs: &str| {
        format!(
            "{}\n[generator]\ntool = \"tools/gen.wasm\"\ntool_sha256 = \"{:x}\"\ninputs = [\"schema.txt\"]\ninputs_sha256 = \"{inputs}\"\noutputs = [\"src/gen.mkt\"]\n",
            manifest("gen", "0.1.0", Some("gen"), "makoto-linear/3", &[]),
            Sha256::digest(tool)
        )
    };
    fs::write(lib.join("Kamotsu.toml"), manifest(&"0".repeat(64))).unwrap();
    let observed = plan(&root, &[])["packages"].as_array().unwrap().iter().find(|p| p["name"] == "gen").unwrap()["generator"]
        ["actual_inputs_sha256"]
        .as_str()
        .unwrap()
        .to_owned();
    fs::write(lib.join("Kamotsu.toml"), manifest(&observed)).unwrap();
    fs::write(root.join("src/consumer.mkt"), "pub fn answer() -> u8 { 42 }\n").unwrap();
    root
}

#[test]
fn approved_plans_proceed_and_changed_plans_stop_before_any_step() {
    let tmp = Dir::new("approval-gate");
    let app = diamond(tmp.path(), false);
    let approved = plan(&app, &[]);
    let digest = approval(&approved, "check");
    // A library root runs no native tool in check, run, test or build.
    assert_eq!(digest, approval(&approved, "build"));
    assert_ne!(digest, approved["plan_digest"].as_str().unwrap());
    for command in [vec!["check"], vec!["test"], vec!["build"]] {
        let mut args = command.clone();
        args.extend(["--expect-plan", &digest]);
        let run = kamotsu_without_lean(&app, &args);
        assert_eq!(run.code, 0, "{command:?}: {}", run.summary());
        let record = run.record("plan-approval").unwrap();
        assert_eq!(record["matched"], true);
        assert_eq!(record["actual"], digest.as_str());
        assert!(run.record("witness-cache").is_some(), "the approved build proceeds");
    }

    // One byte of a dependency changes; the timestamp is preserved.
    let leaf = tmp.path().join("leaf/src/word.mkt");
    edit_one_byte(&leaf, b'2', b'3');
    let changed = plan(&app, &[]);
    let actual = approval(&changed, "check");
    assert_ne!(actual, digest);
    // The build history of the approved `build` names the changed file.
    let run = kamotsu_without_lean(&app, &["build", "--expect-plan", &digest]);
    refused(&run, "K0007");
    mentions(&run, "K0007", &[&digest, &actual, "dependencies/leaf/src/word.mkt", "first affects check", "build history"]);
    let record = run.record("plan-approval").unwrap();
    assert_eq!(record["compared_with"], "build-history");
    assert_eq!(record["changes"][0]["input"], "dependencies/leaf/src/word.mkt");
    // The build history records the refused attempt with no step run.
    for step in ["check", "goals", "search", "native"] {
        let history = ok(kamotsu_without_lean(&app, &["why", "--rebuild", step]), "rebuild");
        assert_eq!(history["exit_code"], 1);
        assert_eq!(history["step_status"], "not-run", "{history}");
    }

    // A root with no history and no plan file still reports both digests.
    let gen = generator_root(tmp.path());
    let before = plan(&gen, &[]);
    let gen_digest = approval(&before, "check");
    let record = tmp.path().join("consumer.plan.json");
    ok(kamotsu_without_lean(&gen, &["plan", "--emit", record.to_str().unwrap(), "--for", "check"]), "plan");
    // The approved plan reaches the generator, which then fails.
    let reached = kamotsu_without_lean(&gen, &["check", "--expect-plan", &gen_digest]);
    assert_eq!(reached.code, 1, "{}", reached.summary());
    assert!(reached.summary().contains("generator for gen"), "{}", reached.summary());
    edit_one_byte(&gen.join("src/consumer.mkt"), b'4', b'5');
    let after = approval(&plan(&gen, &[]), "check");
    for command in ["check", "test", "run", "build"] {
        let run = kamotsu_without_lean(&gen, &[command, "--expect-plan", &gen_digest]);
        refused(&run, "K0007");
        mentions(&run, "K0007", &[&gen_digest, &after, "--emit FILE"]);
    }
    let named = kamotsu_without_lean(&gen, &["check", "--expect-plan", &gen_digest, "--plan-file", record.to_str().unwrap()]);
    refused(&named, "K0007");
    mentions(&named, "K0007", &["src/consumer.mkt", "first affects check", "supplied plan record"]);
    assert_eq!(named.record("plan-approval").unwrap()["compared_with"], "plan-file");
    assert_eq!(named.record("plan-approval").unwrap()["changes"].as_array().unwrap().len(), 1);
}

#[test]
fn plan_files_must_recompute_to_the_approved_digest() {
    let tmp = Dir::new("approval-plan-file");
    let app = diamond(tmp.path(), false);
    fs::write(app.join("src/app.mkt"), "pub fn answer() -> u8 { 42 }\n").unwrap();
    let yesterday = tmp.path().join("yesterday.json");
    let today = tmp.path().join("today.json");
    let emitted = ok(kamotsu_without_lean(&app, &["plan", "--emit", yesterday.to_str().unwrap()]), "plan");
    let old = approval(&emitted, "build");
    edit_one_byte(&app.join("src/app.mkt"), b'4', b'5');
    let current = ok(kamotsu_without_lean(&app, &["plan", "--emit", today.to_str().unwrap()]), "plan");
    let new = approval(&current, "build");
    assert_ne!(old, new);

    // Yesterday's self-consistent record cannot approve today's digest, and vice versa.
    for (digest, file) in [(&new, &yesterday), (&old, &today)] {
        let run = kamotsu_without_lean(&app, &["check", "--expect-plan", digest, "--plan-file", file.to_str().unwrap()]);
        refused(&run, "K0007");
        mentions(&run, "K0007", &["is not the approved plan", digest]);
    }
    // An edited record recomputes to a different digest.
    let tampered = tmp.path().join("tampered.json");
    let mut record: Value = serde_json::from_slice(&fs::read(&yesterday).unwrap()).unwrap();
    record["packages"][0]["policy"] = record["packages"][1]["policy"].clone();
    record["profile"] = Value::String("saniwa/0.1".into());
    fs::write(&tampered, serde_json::to_vec(&record).unwrap()).unwrap();
    let run = kamotsu_without_lean(&app, &["check", "--expect-plan", &old, "--plan-file", tampered.to_str().unwrap()]);
    refused(&run, "K0007");
    mentions(&run, "K0007", &["is not the approved plan"]);
    // The approved record names what changed on a root that has no build history.
    let run = kamotsu_without_lean(&app, &["check", "--expect-plan", &old, "--plan-file", yesterday.to_str().unwrap()]);
    refused(&run, "K0007");
    mentions(&run, "K0007", &["src/app.mkt", &old, &new]);
    // `plan --expect-plan` reports the same comparison without building.
    assert_eq!(kamotsu_without_lean(&app, &["plan", "--expect-plan", &new]).code, 0);
    let run = kamotsu_without_lean(&app, &["plan", "--expect-plan", &old, "--plan-file", yesterday.to_str().unwrap()]);
    assert_eq!(run.code, 1, "{}", run.summary());
    mentions(&run, "K0007", &["src/app.mkt"]);
    // Usage.
    assert_eq!(kamotsu_without_lean(&app, &["check", "--plan-file", today.to_str().unwrap()]).code, 2);
    assert_eq!(kamotsu_without_lean(&app, &["check", "--expect-plan", "sha256:12"]).code, 2);
    assert_eq!(kamotsu_without_lean(&app, &["check", "--expect-plan", &new, "--expect-plan", &new]).code, 2);
    assert_eq!(kamotsu_without_lean(&app, &["fmt", "--expect-plan", &new]).code, 2);
    assert_eq!(kamotsu_without_lean(&app, &["build", "--workspace", "--expect-plan", &new]).code, 2);
    assert_eq!(kamotsu_without_lean(&app, &["plan", "--emit", "x.json", "--for", "release"]).code, 2);
    assert_eq!(kamotsu_without_lean(&app, &["check", "--resolve-tools"]).code, 2);
}

#[test]
fn incomplete_plans_never_satisfy_an_approval() {
    let tmp = Dir::new("approval-incomplete");
    let broken = package(tmp.path(), "broken", "broken", Some("broken"), &[("missing", "../missing")]);
    let any = format!("sha256:{}", "0".repeat(64));
    let run = kamotsu_without_lean(&broken, &["check", "--expect-plan", &any]);
    refused(&run, "K0007");
    mentions(&run, "K0007", &["incomplete"]);

    // A root whose profile is saniwa/0.1 needs the Lean kernel identity in every class.
    let lean = tmp.path().join("lean");
    fs::create_dir_all(lean.join("src")).unwrap();
    fs::write(lean.join("Kamotsu.toml"), manifest("lean", "0.1.0", Some("lean"), "saniwa/0.1", &[])).unwrap();
    fs::write(lean.join("src/lean.mkt"), "").unwrap();
    let shown = plan(&lean, &[]);
    for class in shown["approvals"].as_array().unwrap() {
        assert_eq!(class["kernel_required"], true);
        assert_eq!(class["status"], "not-measured");
        assert_eq!(class["approval_digest"], Value::Null);
    }
    let measured = plan(&lean, &["--resolve-tools"]);
    let check = measured["approvals"].as_array().unwrap().iter().find(|c| c["commands"][0] == "check").unwrap();
    assert_eq!(check["status"], "unavailable");
    assert_eq!(check["approval_digest"], Value::Null);
    let source = shown["plan_digest"].as_str().unwrap();
    for digest in [source, &any] {
        let run = kamotsu_without_lean(&lean, &["check", "--expect-plan", digest]);
        refused(&run, "K0007");
        mentions(&run, "K0007", &["incomplete", "Lean kernel", "never replaced by null"]);
        assert_eq!(run.record("plan-approval").unwrap()["unmeasured"][0], "Lean kernel");
    }
    let file = tmp.path().join("lean.plan.json");
    let emit = kamotsu_without_lean(&lean, &["plan", "--emit", file.to_str().unwrap(), "--for", "check"]);
    assert_ne!(emit.code, 0, "{}", emit.summary());
    assert!(!file.exists());
}

#[test]
fn library_class_digests_do_not_approve_other_commands() {
    let tmp = Dir::new("approval-classes");
    let app = diamond(tmp.path(), false);
    let ordinary = plan(&app, &[]);
    let release = plan(&app, &["--release"]);
    let check = approval(&ordinary, "check");
    let released = approval(&release, "build --release");
    assert_ne!(check, released);
    let run = kamotsu_without_lean(&app, &["build", "--release", "--unreviewed", "--expect-plan", &check]);
    refused(&run, "K0007");
    mentions(&run, "K0007", &["is the approval digest of `check, run, test, build`"]);
    let run = kamotsu_without_lean(&app, &["check", "--expect-plan", &released]);
    refused(&run, "K0007");
    mentions(&run, "K0007", &["is the approval digest of `build --release`"]);
    let source = ordinary["plan_digest"].as_str().unwrap();
    let run = kamotsu_without_lean(&app, &["check", "--expect-plan", source]);
    refused(&run, "K0007");
    mentions(&run, "K0007", &["is the source plan digest"]);
    assert!(!app.join("target/release").exists());
}

/// The tests that need the native tools must be reported as ignored or as failed on a
/// host without them, and never as passed.
#[test]
fn native_qualifications_never_pass_without_the_native_tools() {
    common::assert_native_qualifications(&[
        "binary_classes_and_the_approved_release_on_arm64",
        "checked_build_approvals_bind_the_host_libraries",
        "host_environment_does_not_change_releases",
    ]);
}

#[test]
#[ignore = "requires the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn binary_classes_and_the_approved_release_on_arm64() {
    require_native_tools();
    let tmp = Dir::new("approval-release");
    let app = diamond(tmp.path(), true);
    let ordinary = plan(&app, &["--resolve-tools"]);
    let check = approval(&ordinary, "check");
    let build = approval(&ordinary, "build");
    assert_eq!(build, approval(&ordinary, "test --native"));
    assert_ne!(check, build);
    let file = tmp.path().join("release.plan.json");
    let release = ok(kamotsu_without_lean(&app, &["plan", "--release", "--emit", file.to_str().unwrap()]), "plan");
    let released = approval(&release, "build --release");

    let run = kamotsu_without_lean(&app, &["build", "--expect-plan", &check]);
    refused(&run, "K0007");
    mentions(&run, "K0007", &["is the approval digest of `check, run, test`"]);
    let run = kamotsu_without_lean(&app, &["build", "--release", "--unreviewed", "--expect-plan", &build]);
    refused(&run, "K0007");
    mentions(&run, "K0007", &["is the approval digest of `build, test --native`"]);
    let run = kamotsu_without_lean(&app, &["test", "--native", "--expect-plan", &check]);
    refused(&run, "K0007");

    let accepted = kamotsu_without_lean(&app, &["build", "--release", "--unreviewed", "--expect-plan", &released, "--plan-file", file.to_str().unwrap()]);
    let published = ok(accepted, "release");
    assert!(published["obligations"].as_u64().unwrap() > 0);
    let link = fs::read_link(app.join("target/release")).unwrap();

    edit_one_byte(&tmp.path().join("leaf/src/word.mkt"), b'2', b'3');
    let run = kamotsu_without_lean(&app, &["build", "--release", "--unreviewed", "--expect-plan", &released, "--plan-file", file.to_str().unwrap()]);
    refused(&run, "K0007");
    mentions(&run, "K0007", &["dependencies/leaf/src/word.mkt", &released]);
    assert_eq!(fs::read_link(app.join("target/release")).unwrap(), link);
}

// ---- nothing ambient -------------------------------------------------------------------

/// A binary that signs with BLS: its checked build links the installed OpenSSL and blst.
const SIGNER: &str = "fn main() -> u8 uses io {
    let scalar = [1u8; 32];
    let dst = [100u8];
    let aug = [97u8];
    let message = [98u8, 99u8];
    let mut signature = [0u8; 96];
    let signed = os_bls_sign(&scalar, &message, 2, &dst, &aug, &mut signature);
    0
}
";

/// A binary whose one host operation needs the host runtime and no installed library.
const CLOCK: &str = "fn main() -> u8 uses io {
    let now = os_unix_seconds();
    0
}
";

/// R3: the installed libraries a checked build links, and the SDK and compiler headers
/// its host runtime reads, are in its approval digest, by content. `MAKOTO_BLST_PREFIX`
/// chooses where blst is read and cannot choose its bytes.
#[test]
#[ignore = "requires the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn checked_build_approvals_bind_the_host_libraries() {
    require_native_tools();
    let openssl = Path::new("/opt/homebrew/opt/openssl@3");
    assert!(
        openssl.join("lib/libcrypto.a").is_file() && openssl.join("include/openssl/evp.h").is_file(),
        "this native qualification was asked to run, but OpenSSL 3 with its static archives is not installed in {}",
        openssl.display()
    );
    let tmp = Dir::new("approval-host-libraries");
    let app = package(tmp.path(), "app", "app", None, &[]);
    fs::write(app.join("src/main.mkt"), SIGNER).unwrap();
    let blst = |dir: &str, archive: &[u8]| {
        let prefix = tmp.path().join(dir);
        fs::create_dir_all(prefix.join("include")).unwrap();
        fs::create_dir_all(prefix.join("lib")).unwrap();
        fs::write(prefix.join("include/blst.h"), "#include \"blst_aux.h\"\n").unwrap();
        fs::write(prefix.join("include/blst_aux.h"), "/* aux */\n").unwrap();
        fs::write(prefix.join("lib/libblst.a"), archive).unwrap();
        prefix
    };
    let absent = app.join("absent-elan");
    let run_in = |root: &Path, prefix: &Path, args: &[&str]| {
        common::kamotsu_env(
            root,
            args,
            &[
                ("ELAN_HOME", absent.to_str().unwrap()),
                ("KAMOTSU_EVIDENCE_CACHE", "off"),
                ("MAKOTO_BLST_PREFIX", prefix.to_str().unwrap()),
            ],
        )
    };
    let run = |prefix: &Path, args: &[&str]| run_in(&app, prefix, args);
    let planned = |prefix: &Path, args: &[&str]| {
        let mut all = vec!["plan", "--resolve-tools"];
        all.extend_from_slice(args);
        ok(run(prefix, &all), "plan")
    };
    let location = |plan: &Value| {
        let libraries = plan["host_libraries"]["libraries"].as_array().unwrap();
        assert_eq!(libraries.iter().map(|l| l["name"].as_str().unwrap()).collect::<Vec<_>>(), ["blst", "openssl"], "{plan}");
        assert_eq!(libraries[1]["libraries"].as_object().unwrap().keys().collect::<Vec<_>>(), ["lib/libcrypto.a"]);
        libraries[0]["location"].as_str().unwrap().to_owned()
    };

    // The same bytes under two prefixes: every approval digest is the same.
    let first = blst("first", b"archive one");
    let second = blst("elsewhere/second", b"archive one");
    let (a, b) = (planned(&first, &[]), planned(&second, &[]));
    assert_eq!(a["host_libraries"]["status"], "resolved", "{a}");
    assert_ne!(location(&a), location(&b));
    assert_eq!(a["approvals"], b["approvals"]);
    let (check, build) = (approval(&a, "check"), approval(&a, "build"));
    assert_eq!(build, approval(&a, "test --native"));
    let release = planned(&first, &["--release"]);
    assert_eq!(release["host_libraries"]["status"], "not-applicable", "{release}");
    let file = tmp.path().join("build.plan.json");
    ok(run(&first, &["plan", "--emit", file.to_str().unwrap(), "--for", "build"]), "plan");

    // The headers the host runtime's sources read have one identity under both
    // prefixes, and the approved record of the checked build holds it.
    let headers = |plan: &Value| plan["host_libraries"]["runtime_headers"].as_str().unwrap_or_else(|| panic!("no runtime headers in {plan}")).to_owned();
    assert_eq!(headers(&a), headers(&b));
    assert_eq!(a["host_libraries"]["operations"], serde_json::json!(["operating system", "cryptography", "BLS signing"]), "{a}");
    let record = |file: &Path| serde_json::from_slice::<Value>(&fs::read(file).unwrap()).unwrap();
    assert_eq!(record(&file)["native"]["host_runtime"], headers(&a), "{}", record(&file));
    // The inventory is what the compiler reads, through the library headers too. A
    // `blst.h` that includes one more SDK header gives the runtime another identity.
    let including = blst("including", b"archive one");
    fs::write(including.join("include/blst.h"), "#include <fnmatch.h>\n#include \"blst_aux.h\"\n").unwrap();
    let wider = planned(&including, &[]);
    assert_ne!(headers(&wider), headers(&a));
    assert_ne!(approval(&wider, "build"), build);
    assert_eq!(approval(&wider, "check"), check);

    // A root whose one host operation links no library still compiles the host
    // runtime: its checked classes bind the runtime's headers, with no prefix read.
    let clock = package(tmp.path(), "clock", "clock", None, &[]);
    fs::write(clock.join("src/main.mkt"), CLOCK).unwrap();
    let nowhere = tmp.path().join("nowhere");
    let timed = ok(run_in(&clock, &nowhere, &["plan", "--resolve-tools"]), "plan");
    assert_eq!(timed["host_libraries"]["status"], "resolved", "{timed}");
    assert_eq!(timed["host_libraries"]["operations"], serde_json::json!(["operating system"]), "{timed}");
    assert_eq!(timed["host_libraries"]["libraries"], serde_json::json!([]), "{timed}");
    // Fewer units than the signer's runtime, so fewer headers and another identity.
    assert_ne!(headers(&timed), headers(&a));
    let clock_file = tmp.path().join("clock.plan.json");
    ok(run_in(&clock, &nowhere, &["plan", "--emit", clock_file.to_str().unwrap(), "--for", "build"]), "plan");
    let native = record(&clock_file)["native"].clone();
    assert_eq!(native["host_runtime"], headers(&timed), "{native}");
    assert!(native.get("host_libraries").is_none(), "{native}");
    assert_eq!(ok(run_in(&clock, &nowhere, &["plan", "--resolve-tools", "--release"]), "plan")["host_libraries"]["status"], "not-applicable");
    // The same root without the operation binds no host input: its record is the one
    // that predates the field, and its checked approval is another digest.
    fs::write(clock.join("src/main.mkt"), CLOCK.replace("os_unix_seconds()", "7u8")).unwrap();
    let plain = ok(run_in(&clock, &nowhere, &["plan", "--resolve-tools"]), "plan");
    assert_eq!(plain["host_libraries"]["status"], "not-applicable", "{plain}");
    let plain_file = tmp.path().join("plain.plan.json");
    ok(run_in(&clock, &nowhere, &["plan", "--emit", plain_file.to_str().unwrap(), "--for", "build"]), "plan");
    let native = record(&plain_file)["native"].clone();
    assert!(native.get("host_runtime").is_none() && native.get("host_libraries").is_none(), "{native}");
    assert_eq!(native.as_object().unwrap().keys().collect::<Vec<_>>(), ["compiler", "inspector", "linker", "recipe", "sdk"]);

    // Another archive under the second prefix: the checked classes change, and the
    // classes that link no installed library do not.
    fs::write(second.join("lib/libblst.a"), b"archive two").unwrap();
    let c = planned(&second, &[]);
    assert_eq!(approval(&c, "check"), check);
    assert_ne!(approval(&c, "build"), build);
    assert_eq!(approval(&c, "build"), approval(&c, "test --native"));
    assert_eq!(planned(&second, &["--release"])["approvals"], release["approvals"]);

    // The approved digest is refused under the changed archive before anything is
    // compiled, and the approved record names the changed library file.
    for command in [&["build"][..], &["test", "--native"]] {
        let mut args = command.to_vec();
        args.extend_from_slice(&["--expect-plan", &build, "--plan-file", file.to_str().unwrap()]);
        let run = run(&second, &args);
        refused(&run, "K0007");
        mentions(&run, "K0007", &["refused before building", "host library blst lib/libblst.a", "first affects native"]);
        let record = run.record("plan-approval").unwrap();
        assert_eq!(record["matched"], false, "{record}");
        assert_eq!(record["changes"].as_array().unwrap().len(), 1, "{record}");
    }
    assert!(!app.join("target/debug").exists());

    // A prefix that does not hold the library leaves the checked classes incomplete.
    let empty = tmp.path().join("empty");
    fs::create_dir(&empty).unwrap();
    let run_empty = run(&empty, &["build", "--expect-plan", &build]);
    refused(&run_empty, "K0007");
    mentions(&run_empty, "K0007", &["is incomplete", "host libraries and host runtime headers of the checked native build", "never replaced by null"]);
    let incomplete = planned(&empty, &[]);
    assert_eq!(approval(&incomplete, "check"), check);
    let class = incomplete["approvals"].as_array().unwrap().iter().find(|c| c["commands"].as_array().unwrap().contains(&Value::from("build"))).unwrap();
    assert_eq!(class["status"], "unavailable", "{class}");
    assert!(class["approval_digest"].is_null(), "{class}");
    assert_eq!(incomplete["host_libraries"]["status"], "unresolved", "{incomplete}");

    // The approved bytes pass the gate under either prefix that holds them.
    fs::write(second.join("lib/libblst.a"), b"archive one").unwrap();
    for prefix in [&first, &second] {
        let run = run(prefix, &["build", "--expect-plan", &build]);
        assert_eq!(run.record("plan-approval").unwrap()["matched"], true, "{}", run.summary());
    }
    let run = run(&first, &["check", "--expect-plan", &check]);
    assert_eq!(run.record("plan-approval").unwrap()["matched"], true, "{}", run.summary());
}

struct Host<'a> {
    cwd: &'a Path,
    package: &'a str,
    env: Vec<(&'static str, String)>,
}

impl Host<'_> {
    fn run(&self, args: &[&str]) -> Run {
        let mut c = Command::new(env!("CARGO_BIN_EXE_kamotsu"));
        c.env_clear().current_dir(self.cwd).args(["--message-format", "json", "--package", self.package]).args(args);
        for (k, v) in &self.env {
            c.env(k, v);
        }
        let out = c.output().unwrap();
        Run {
            code: out.status.code().unwrap_or(-1),
            messages: String::from_utf8_lossy(&out.stdout).lines().filter_map(|l| serde_json::from_str(l).ok()).collect(),
            stdout: out.stdout,
            stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
        }
    }
}

fn tree(dir: &Path) -> BTreeMap<String, Vec<u8>> {
    let mut out = BTreeMap::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(path) = stack.pop() {
        for entry in fs::read_dir(&path).unwrap() {
            let entry = entry.unwrap().path();
            if entry.is_dir() {
                stack.push(entry);
            } else {
                out.insert(entry.strip_prefix(dir).unwrap().display().to_string(), fs::read(&entry).unwrap());
            }
        }
    }
    out
}

/// Plans need no native tool, so every host compares them.
#[test]
fn host_environment_does_not_change_plans() {
    hostile_environment("approval-hostile", false);
}

#[test]
#[ignore = "requires the Xcode tools of recipe cc-macos-arm64/1 on arm64 macOS; run with `-- --ignored`"]
fn host_environment_does_not_change_releases() {
    require_native_tools();
    hostile_environment("approval-hostile-release", true);
}

fn hostile_environment(name: &str, release: bool) {
    let tmp = Dir::new(name);
    let base = tmp.path();
    let first = base.join("first");
    let second = base.join("elsewhere/second");
    diamond(&first, true);
    diamond(&second, true);
    let fake = base.join("fake-bin");
    fs::create_dir(&fake).unwrap();
    for tool in ["cc", "clang", "ld", "xcrun", "git", "lean", "lake"] {
        let path = fake.join(tool);
        fs::write(&path, "#!/bin/sh\necho hostile >&2\nexit 1\n").unwrap();
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
    }
    for dir in ["home-a", "cache-a", "home-b", "tmp-b", "home-c"] {
        fs::create_dir(base.join(dir)).unwrap();
    }
    let path = |p: &Path| p.display().to_string();
    let absent = path(&base.join("absent-elan"));
    let first_app = path(&first.join("app"));
    let a = Host {
        cwd: &first,
        package: &first_app,
        env: vec![
            ("PATH", "/usr/bin:/bin".into()),
            ("HOME", path(&base.join("home-a"))),
            ("XDG_CACHE_HOME", path(&base.join("cache-a"))),
            ("ELAN_HOME", absent.clone()),
            ("TZ", "UTC".into()),
            ("LANG", "C".into()),
            ("LC_ALL", "C".into()),
        ],
    };
    // Relative --package from a different working directory, other caches, locale and
    // time zone, junk compiler variables and failing tools first on PATH.
    let second_src = second.join("app/src");
    let b = Host {
        cwd: &second_src,
        package: "..",
        env: vec![
            ("PATH", format!("{}:/usr/bin:/bin", path(&fake))),
            ("HOME", path(&base.join("home-b"))),
            ("ELAN_HOME", absent.clone()),
            ("TMPDIR", path(&base.join("tmp-b"))),
            ("TZ", "Asia/Tokyo".into()),
            ("LANG", "ja_JP.UTF-8".into()),
            ("LC_ALL", "ja_JP.UTF-8".into()),
            ("CC", "/usr/bin/false".into()),
            ("CFLAGS", "-DHOSTILE=1 -O0 -g".into()),
            ("LDFLAGS", "-Wl,-hostile".into()),
            ("CPATH", "/nonexistent/include".into()),
            ("LIBRARY_PATH", "/nonexistent/lib".into()),
            ("SDKROOT", "/nonexistent/SDK".into()),
            ("DEVELOPER_DIR", "/nonexistent/Developer".into()),
            ("MACOSX_DEPLOYMENT_TARGET", "10.4".into()),
            ("KAMOTSU_JOBS", "1".into()),
            ("SOURCE_DATE_EPOCH", "1".into()),
        ],
    };
    let home_c = path(&base.join("home-c"));
    let c = Host {
        cwd: base,
        package: "first/app",
        env: vec![("PATH", "/usr/bin:/bin".into()), ("HOME", home_c), ("ELAN_HOME", absent), ("LANG", "fr_FR.ISO8859-1".into())],
    };
    let digests = |host: &Host, args: &[&str]| {
        let mut all = vec!["plan"];
        all.extend_from_slice(args);
        let plan = ok(host.run(&all), "plan");
        let approvals: Vec<_> = plan["approvals"].as_array().unwrap().iter().map(|a| a["approval_digest"].clone()).collect();
        (plan["plan_digest"].clone(), approvals)
    };
    for args in [&[][..], &["--release"][..]] {
        let expected = digests(&a, args);
        assert_eq!(digests(&b, args), expected, "{args:?}");
        assert_eq!(digests(&c, args), expected, "{args:?}");
    }
    if !release {
        return;
    }
    // The measured tool identities are the same under both environments.
    let (_, approvals) = digests(&a, &["--release", "--resolve-tools"]);
    assert_eq!(digests(&b, &["--release", "--resolve-tools"]).1, approvals);
    let approved = approvals[0].as_str().unwrap().to_owned();
    // Each release starts from its own empty witness store and evidence cache (the
    // defaults under the fresh HOME and XDG_CACHE_HOME).
    let mut outputs = Vec::new();
    for (host, root) in [(&a, &first), (&b, &second)] {
        let release = ok(host.run(&["build", "--release", "--unreviewed", "--expect-plan", &approved]), "release");
        let published = root.join("app/target/release");
        outputs.push((release, tree(&published)));
    }
    let (ra, ta) = &outputs[0];
    let (rb, tb) = &outputs[1];
    for field in ["obligations", "artifact", "ofuda"] {
        assert_eq!(ra[field], rb[field], "{field}");
    }
    assert_eq!(ta.keys().collect::<Vec<_>>(), tb.keys().collect::<Vec<_>>());
    assert_eq!(ta["app"], tb["app"], "executable bytes differ");
    assert_eq!(ta["app.ofuda"], tb["app.ofuda"], "Ofuda bytes differ under empty caches");
    assert_eq!(ta, tb, "evidence bytes differ under empty caches");
    assert!(base.join("cache-a/kamotsu/witnesses/v2").is_dir());
    assert!(base.join("home-b/.cache/kamotsu/witnesses/v2").is_dir());
}
