//! Directional compatibility through the public command. Each test owns its sources,
//! control directory and certificates. Replay runs with the producer switched off.
mod common;

use common::{copy_dir, copy_package, edit, kamotsu_env, Dir, Run};
use makoto_base::{digest, from_canonical, to_canonical, Digest, DigestKind};
use serde_json::{json, Value};
use std::fs;
use std::path::{Path, PathBuf};

const SCHEMA: &str = "makoto.compat-certificate.v1";
const LIBRARY: &str = "[package]\nname = 'sample'\nversion = '1.0.0'\nedition = '2027'\n\
    [toolchain]\nmakoto = '0.1.0'\n[library]\nmodules = ['api']\n";

struct Pair {
    tmp: Dir,
    old: PathBuf,
    new: PathBuf,
}

impl Pair {
    fn empty(label: &str) -> Self {
        let tmp = Dir::new(label);
        let old = tmp.path().join("old");
        let new = tmp.path().join("new");
        fs::create_dir(&old).unwrap();
        fs::create_dir(&new).unwrap();
        Self { tmp, old, new }
    }

    fn example(name: &str) -> Self {
        let pair = Self::empty(name);
        let src = common::repo().join("examples").join(name);
        for dest in [&pair.old, &pair.new] { copy_package(&src, dest); }
        pair
    }

    fn library(label: &str, old: &str, new: &str) -> Self {
        let pair = Self::empty(label);
        for (dir, src) in [(&pair.old, old), (&pair.new, new)] {
            fs::create_dir(dir.join("src")).unwrap();
            fs::write(dir.join("Kamotsu.toml"), LIBRARY).unwrap();
            fs::write(dir.join("src/api.mkt"), src).unwrap();
        }
        pair
    }

    fn specs(&self, old: &str, new: &str) {
        fs::write(self.old.join("src/api.spec.mkt"), old).unwrap();
        fs::write(self.new.join("src/api.spec.mkt"), new).unwrap();
    }

    fn run(&self, from: &Path, to: &Path, args: &[&str], no_search: bool) -> Run {
        let mut cmd = vec!["compat", "--from", from.to_str().unwrap(), "--to", to.to_str().unwrap()];
        cmd.extend_from_slice(args);
        let mut env = vec![("KAMOTSU_EVIDENCE_CACHE", "off"), ("GIT_ALLOW_PROTOCOL", "file")];
        if no_search { env.push(("KAMOTSU_COMPAT_NO_SEARCH", "1")); }
        kamotsu_env(self.tmp.path(), &cmd, &env)
    }

    fn issue(&self, expected: &str) -> Value {
        verdict(&self.run(&self.old, &self.new, &["--cert-dir", "certificates"], false), expected)
    }

    fn path(&self, msg: &Value) -> PathBuf {
        let mut path = self.tmp.path().join("certificates");
        for key in ["from", "to", "certificate"] {
            path.push(msg[key].as_str().unwrap().parse::<Digest>().unwrap().to_hex());
        }
        path.join("record.json")
    }

    fn record(&self, msg: &Value) -> Value {
        let path = self.path(msg);
        let rec = from_canonical(&fs::read_to_string(&path).unwrap()).unwrap();
        assert_eq!(msg["certificate"], record_hash(&rec).to_string());
        assert_eq!(rec["schema"], SCHEMA);
        for key in ["baseline", "verdict", "break", "added_modules", "narrowed"] {
            assert_eq!(rec[key], msg[key], "{key}");
        }
        rec
    }

    fn replay(&self, path: &Path) -> Run {
        self.run(&self.old, &self.new, &["--replay", path.to_str().unwrap()], true)
    }

    fn checked(&self, expected: &str) -> Value {
        let msg = self.issue(expected);
        let rec = self.record(&msg);
        let replay = verdict(&self.replay(&self.path(&msg)), expected);
        assert_eq!(replay["replayed"], true, "{replay}");
        assert_eq!(replay["certificate"], msg["certificate"]);
        rec
    }
}

fn verdict(run: &Run, expected: &str) -> Value {
    let code = match expected { "compatible" => 0, "incompatible" => 1, "unknown" => 3, _ => unreachable!() };
    assert_eq!(run.code, code, "{}\n{}", run.summary(), run.stderr);
    let m = run.record("compat").unwrap_or_else(|| panic!("{}", run.summary()));
    assert_eq!(m["schema"], "makoto.kamotsu.message.v0");
    assert_eq!(m["verdict"], expected, "{m}");
    if expected == "unknown" {
        assert!(run.has_error("K0210") && m["certificate"].is_null() && m["break"].is_null(), "{m}");
        assert!(!m["open"].as_array().unwrap().is_empty(), "{m}");
    } else if expected == "incompatible" {
        assert!(run.has_error("K0209") && m["break"].is_object(), "{m}");
    } else {
        assert!(m["break"].is_null() && m["open"] == json!([]), "{m}");
    }
    m.clone()
}

fn rejected(run: Run) {
    assert!(run.code == 1 && run.has_error("K0211") && run.record("compat").is_none(), "{}", run.summary());
}

fn record_hash(rec: &Value) -> Digest {
    let tagged = to_canonical(&json!([SCHEMA, rec])).unwrap();
    digest(DigestKind::Source, tagged.as_bytes())
}

/// Place a forgery under its *correct* content-addressed directory. Copy only objects
/// referenced by its rows, so a substituted proof tests replay beyond file coverage.
fn forged(path: &Path, rec: &Value) -> PathBuf {
    let original = path.parent().unwrap();
    let dest = original.parent().unwrap().join(record_hash(rec).to_hex());
    assert_ne!(dest, original);
    fs::create_dir_all(dest.join("evidence")).unwrap();
    for row in rec["goals"].as_array().unwrap() {
        let hex = row[3].as_str().unwrap().parse::<Digest>().unwrap().to_hex();
        fs::copy(original.join("evidence").join(&hex), dest.join("evidence").join(&hex)).unwrap();
    }
    let file = dest.join("record.json");
    fs::write(&file, to_canonical(rec).unwrap()).unwrap();
    file
}

fn semantic(rec: &Value, rule: &str) -> Vec<Value> {
    let br = &rec["break"];
    assert_eq!(br["rule"], rule, "{br}");
    let rows = rec["goals"].as_array().unwrap();
    assert!(rows.iter().any(|r| r[0] == "refutation"), "{br}");
    assert!(rows.iter().all(|r| matches!(r[0].as_str(), Some("old" | "new" | "refutation"))));
    br["bindings"].as_array().unwrap().clone()
}

#[test]
fn transfer_comment_replays() {
    let pair = Pair::example("transfer");
    edit(&pair.new.join("src/bank.spec.mkt"), "Acceptance package 2", "Comment-only edit");
    // A malformed historical preference on either side cannot take part in qualification.
    for dir in [&pair.old, &pair.new] { fs::write(dir.join("Kamotsu.lock"), b"bad proof lock\n").unwrap(); }
    let msg = pair.issue("compatible");
    assert_ne!(msg["from"], msg["to"]);
    let rec = pair.record(&msg);
    assert_eq!(rec["narrowed"], json!([]));
    let rows = rec["goals"].as_array().unwrap();
    for phase in ["old", "new"] { assert!(rows.iter().any(|r| r[0] == phase)); }
    let path = pair.path(&msg);
    let bytes = fs::read(&path).unwrap();
    assert_eq!(verdict(&pair.replay(&path), "compatible")["replayed"], true);
    // A second empty store must receive the same record and the same evidence bytes.
    let second = verdict(&pair.run(&pair.old, &pair.new, &["--cert-dir", "second"], false), "compatible");
    assert_eq!(msg["certificate"], second["certificate"]);
    let other = pair.tmp.path().join("second").join(path.strip_prefix(pair.tmp.path().join("certificates")).unwrap());
    assert_eq!(fs::read(&other).unwrap(), bytes);
    for r in rows {
        let file = Path::new("evidence").join(r[3].as_str().unwrap().parse::<Digest>().unwrap().to_hex());
        assert_eq!(fs::read(path.parent().unwrap().join(&file)).unwrap(), fs::read(other.parent().unwrap().join(file)).unwrap());
    }
    for dir in [&pair.old, &pair.new] { assert_eq!(fs::read(dir.join("Kamotsu.lock")).unwrap(), b"bad proof lock\n"); }
}

#[test]
fn transfer_failed_balance_counterexample() {
    let pair = Pair::example("transfer");
    edit(&pair.new.join("src/bank.spec.mkt"), "    ensures !result ==> from == old(from) && to == old(to)\n", "");
    let caller = common::kamotsu_without_lean(&pair.new, &["check"]);
    assert_eq!(caller.code, 1, "{}", caller.summary());
    assert!(caller.messages.iter().any(|m| m["code"] == "K0201"
        && m["message"].as_str().is_some_and(|s| s.contains("main::insufficient_funds_change_nothing#"))),
        "{}", caller.summary());
    let rec = pair.checked("incompatible");
    let w = semantic(&rec, "outcome");
    assert!(rec["break"]["item"].as_str().unwrap().ends_with("bank::transfer"));
    assert_eq!(w.len(), 6);
    let word = |i: usize| u128::from(w[i].as_str().unwrap().parse::<u64>().unwrap());
    let (a, b, amount, after_a, after_b) = (word(0), word(1), word(2), word(4), word(5));
    assert_eq!(w[3], false);
    assert!(a < amount || b + amount > u128::from(u64::MAX));
    assert_eq!(a + b, after_a + after_b);
    assert_ne!((a, b), (after_a, after_b));
    assert!(rec["goals"].as_array().unwrap().iter().any(|r|
        r[0] == "old" && r[1].as_str().unwrap().contains("insufficient_funds_change_nothing")));
    assert!(!rec["goals"].as_array().unwrap().iter().any(|r|
        r[0] == "new" && r[1].as_str().unwrap().contains("insufficient_funds_change_nothing")));
}

#[test]
fn search_sorted_counterexample() {
    let pair = Pair::example("search");
    edit(&pair.new.join("src/search.spec.mkt"), "forall |i in 0..a.len(), j in i..a.len()| a[i] <= a[j]", "true");
    let rec = pair.checked("incompatible");
    assert_eq!(semantic(&rec, "spec_equality"), [json!(["1", "0"])]);
    assert!(rec["break"]["item"].as_str().unwrap().ends_with("search::sorted"));
}

#[test]
fn rate_unfolds_through_private_helper() {
    let src = "spec fn helper(x: int) -> int { x }\npub spec fn rate(x: int) -> int { helper(x) }";
    let pair = Pair::library("rate", src, &src.replace("{ x }", "{ x + 1 }"));
    let rec = pair.checked("incompatible");
    assert_eq!(semantic(&rec, "spec_equality"), [json!("0")]);
    assert!(rec["break"]["item"].as_str().unwrap().ends_with("api::rate"));
    fs::write(pair.new.join("src/api.mkt"), src.replace("{ x }", "{ x + 0 }")).unwrap();
    let equivalent = pair.checked("compatible");
    assert!(equivalent["goals"].as_array().unwrap().iter().any(|r| r[0] == "comparison" && r[1].as_str().unwrap().contains("::rate#")));
}

#[test]
fn pick_replays_old_observation() {
    let body = "pub fn pick() -> u8 { 1 }";
    let pair = Pair::library("pick", body, body);
    let old = "pub fn pick() -> u8 ensures result == 0 || result == 1;\nexample pick() == 0;\nexample pick() != 2;";
    pair.specs(old, &old.replace("result == 0 || result == 1", "result == 1").replace("pick() == 0", "pick() == 1"));
    assert!(semantic(&pair.checked("incompatible"), "sealed_example").is_empty());

    // Widening admits an outcome the old negative example excluded.
    let wider = old.replace("result == 0 || result == 1", "result <= 2").replace("pick() != 2", "pick() != 3");
    pair.specs(old, &wider);
    assert!(semantic(&pair.checked("incompatible"), "sealed_example").is_empty());

    // OLD supplies the proposed result of the example, even when NEW changes its helper.
    let helper = format!("spec fn seed() -> u8 {{ 0 }}\n{}", old.replace("pick() == 0", "pick() == seed()"));
    pair.specs(&helper, &helper.replace("{ 0 }", "{ 1 }").replace("result == 0 || result == 1", "result == 1"));
    assert!(semantic(&pair.checked("incompatible"), "sealed_example").is_empty());

    // Each changed contract still admits the examples shipped by NEW. The OLD tuple
    // checks an independently specified ghost value and a before => after pair.
    for (body, old, new) in [
        ("pub fn pick(ghost k: u8) -> u8 { 1 }",
         "pub fn pick(ghost k: u8) -> u8 ensures result == 1 || result == k; example pick(0) == 0; example pick(2) != 3;",
         "pub fn pick(ghost k: u8) -> u8 ensures result == 1; example pick(0) == 1; example pick(2) != 3;"),
        ("pub fn pick(x: &mut u8) { x = 1; }",
         "pub fn pick(x: &mut u8) ensures x == old(x) || x == 1; example pick(0 => 0); example pick(2 => 3) != ();",
         "pub fn pick(x: &mut u8) ensures x == 1; example pick(0 => 1); example pick(2 => 3) != ();"),
    ] {
        let pair = Pair::library("pick-input", body, body);
        pair.specs(old, new);
        assert!(semantic(&pair.checked("incompatible"), "sealed_example").is_empty());
    }
}

#[test]
fn surface_source_facts() {
    fn delta(pair: &Pair, rule: &str) {
        let r = pair.checked("incompatible");
        assert_eq!(r["break"]["rule"], rule, "{}", r["break"]);
        assert!(r["break"].get("old").is_some() && r["break"].get("new").is_some());
        assert_eq!(r["goals"], json!([]));
    }
    for (old, new, rule) in [
        ("pub const UNUSED: u8 = 3;", "", "removed"),
        ("pub struct S { pub x: u8, secret: bool }", "pub struct S { x: u8, secret: bool }", "field-access/x"),
        ("pub struct S { pub x: u8 }", "pub struct S { pub x: u8, pub y: u8 }", "constructor"),
        ("#[derive(Copy)] pub struct S { pub x: u8 }", "pub struct S { pub x: u8 }", "copy"),
        ("pub enum E { A, B }", "pub enum E { A, B, C }", "variants"),
        ("pub const K: u8 = 1;", "pub const K: u8 = 2;", "constant-value"),
    ] {
        delta(&Pair::library("declaration", old, new), rule);
    }
    let access = Pair::library("access", "pub fn f() {}", "pub fn f() {}");
    access.specs("pub fn f();", "");
    delta(&access, "spec-file-access");
    // A private function is absent from the public typed surface. Its owner's union
    // of declared effects still participates, even with unchanged grants on both sides.
    let effects = Pair::library("effects", "fn private() {}", "fn private() uses io {}");
    for dir in [&effects.old, &effects.new] {
        fs::write(dir.join("Kamotsu.toml"), format!("{LIBRARY}\n[capabilities]\nio = true\n")).unwrap();
    }
    delta(&effects, "declared-effects");
    let grants = Pair::library("grants", "", "");
    fs::write(grants.new.join("Kamotsu.toml"), format!("{LIBRARY}\n[capabilities]\nio = true\n")).unwrap();
    delta(&grants, "grants");
    let policy = Pair::library("policy", "", "");
    for (dir, minimum) in [(&policy.old, 2), (&policy.new, 1)] {
        fs::write(dir.join("Kotowari.toml"), format!("[specification]\npositive_examples = {minimum}\n")).unwrap();
    }
    delta(&policy, "policy/positive_examples");

    let old = "pub enum E { A, B } pub struct S { pub x: u8, pub y: E } type N = u8; pub type T = N;";
    let new = "pub enum E { B, A } pub struct S { pub y: E, pub x: u8 } type N = u8; pub type T = u8;";
    let additions = Pair::library("add-module", old, new);
    fs::write(additions.new.join("Kamotsu.toml"), LIBRARY.replace("['api']", "['api', 'extra']")).unwrap();
    fs::write(additions.new.join("src/extra.mkt"), "").unwrap();
    let r = additions.checked("compatible");
    assert_eq!(r["added_modules"], json!([["sample","extra"]]));
    let consumer = additions.tmp.path().join("consumer");
    fs::create_dir_all(consumer.join("src")).unwrap();
    let manifest = "[package]\nname='consumer'\nversion='1.0.0'\nedition='2027'\n[toolchain]\nmakoto='0.1.0'\n\
        [dependencies]\nsample={path='../old'}\n";
    fs::write(consumer.join("src/main.mkt"), "mod extra; fn main() {}").unwrap();
    fs::write(consumer.join("src/extra.mkt"), "").unwrap();
    fs::write(consumer.join("Kamotsu.toml"), manifest).unwrap();
    let check = || common::kamotsu_without_lean(&consumer, &["check"]);
    let previous = check();
    assert_eq!(previous.code, 0, "{}", previous.summary());
    fs::write(consumer.join("Kamotsu.toml"), manifest.replace("../old", "../new")).unwrap();
    let collision = check();
    assert_eq!(collision.code, 1, "{}", collision.summary());
    assert!(collision.summary().contains("extra") && collision.summary().contains("module"), "{}", collision.summary());
}

#[test]
fn typed_entry_and_frame() {
    let ghost = "pub fn read(ghost k: u8) -> u8 { 1 }";
    let old = "pub fn read(ghost k: u8) -> u8 requires k >= 0 ensures result == 1;\n\
        example read(1) == 1; example read(1) != 2;";
    let pair = Pair::library("ghost", ghost, ghost);
    pair.specs(old, &old.replace(">= 0", "> 0"));
    assert_eq!(semantic(&pair.checked("incompatible"), "precondition"), [json!("0")]);

    // Same private refinement name, narrowed predicate on a value parameter.
    let body = "pub fn read(k: Small) -> u8 { 1 }";
    let decl = "type Small = u8 where self < 3;\npub fn read(k: Small) -> u8 ensures result == 1;\n\
        example read(1) == 1; example read(1) != 2;";
    let pair = Pair::library("refined-entry", body, body);
    pair.specs(decl, &decl.replace("< 3", "< 2"));
    assert_eq!(semantic(&pair.checked("incompatible"), "precondition"), [json!("2")]);

    let body = "pub fn read(x: &mut u8, d: &u8) -> u8 { x }";
    let first = "ensures result == old(x + d) - d";
    let last = "ensures x == old(x + d) - d";
    let decl = format!("pub fn read(x: &mut u8, d: &u8) -> u8 requires d > 0 {first} {last};\n\
        example read(2 => 2, 1) == 2; example read(2 => 3, 1) != 3;");
    for (omitted, final_referent) in [(first, false), (last, true)] {
        let pair = Pair::library("frame", body, body);
        pair.specs(&decl, &decl.replace(omitted, ""));
        let msg = pair.issue("incompatible");
        let path = pair.path(&msg);
        let rec = pair.record(&msg);
        assert_eq!(verdict(&pair.replay(&path), "incompatible")["certificate"], msg["certificate"]);
        let w = semantic(&rec, "outcome");
        assert_eq!(w.len(), 4);
        assert_ne!(w[1], "0");
        if final_referent {
            assert_eq!(w[0], w[2]);
            assert_ne!(w[0], w[3]);
        } else {
            assert_eq!(w[0], w[3]);
            assert_ne!(w[0], w[2]);
        }
        if final_referent {
            for fake in [
                json!(["256", "1", "0", "1"]),            // outside the source word
                json!(["0", "1", "0", "1", "2"]),       // a fictitious final shared referent
                json!([w[3], w[1], w[2], w[0]]),         // swap entry and final
                json!(["0", "0", "0", "1"]),            // violates requires
            ] {
                let mut modified = rec.clone();
                modified["break"]["bindings"] = fake;
                rejected(pair.replay(&forged(&path, &modified)));
            }
        }
    }

    let body = "pub fn read(s: &mut [u8]) -> u8 { 0 }";
    let decl = "pub fn read(s: &mut [u8]) -> u8 ensures result == 0;\n\
        example read([] => []) == 0; example read([] => []) != 2;";
    let pair = Pair::library("slice-frame", body, body);
    pair.specs(decl, &decl.replace("result == 0", "result <= 1"));
    let msg = pair.issue("incompatible");
    let path = pair.path(&msg);
    let mut rec = pair.record(&msg);
    let w = semantic(&rec, "outcome");
    assert_eq!(w[0].as_array().unwrap().len(), w[2].as_array().unwrap().len());
    rec["break"]["bindings"] = json!([[], "1", ["0"]]);
    rejected(pair.replay(&forged(&path, &rec)));
}

#[test]
fn unknown_is_not_a_break() {
    let pair = Pair::library("hidden", "pub struct Handle { x: u8 }", "pub struct Handle { tag: bool }");
    let hidden = pair.issue("unknown");
    assert!(hidden["open"].as_array().unwrap().iter().any(|o| o["rule"] == "representation"));
    assert!(!pair.tmp.path().join("certificates").join(hidden["from"].as_str().unwrap().parse::<Digest>().unwrap().to_hex()).exists());

    let body = "pub fn pick() -> u8 { 1 }";
    let old = "pub fn pick() -> u8 ensures result <= 1; example pick() == 1; example pick() != 2;";
    let pair = Pair::library("narrowed", body, body);
    pair.specs(old, &old.replace("<= 1", "== 1"));
    let exhausted = verdict(&pair.run(&pair.old, &pair.new, &["--cert-dir", "denied"], true), "unknown");
    assert!(!pair.tmp.path().join("denied").join(exhausted["from"].as_str().unwrap().parse::<Digest>().unwrap().to_hex()).exists());
    let proved = pair.checked("compatible");
    assert_eq!(proved["narrowed"], json!(["sample/api::pick"]));
}

/// Two canonical format-1 snapshots of sample -> leaf. The root and both versions
/// stay fixed; the authenticated leaf bytes and its pin move at the same coordinate.
fn pinned_replay_control() {
    use sha2::{Digest as _, Sha256};

    fn snapshot(dir: &Path, leaf_source: &str) {
        let mut lock = "format = 1\nroot = \"sample\"\n".to_string();
        for (name, manifest, file, contents) in [
            ("leaf", LIBRARY.replace("'sample'", "'leaf'").replace("'api'", "'leaf'"), "src/leaf.mkt", leaf_source),
            ("sample", format!("{LIBRARY}\n[dependencies]\nleaf = {{ path = '../leaf' }}\n"), "src/api.mkt", ""),
        ] {
            let mut hash = Sha256::new();
            for (path, contents) in [("Kamotsu.toml", manifest.as_str()), (file, contents)] {
                hash.update(b"100644 ");
                hash.update(path);
                hash.update([0]);
                hash.update(Sha256::digest(contents));
            }
            let object = format!("{:x}", hash.finalize());
            let dest = dir.join("objects").join(&object);
            fs::create_dir_all(dest.join("src")).unwrap();
            fs::write(dest.join("Kamotsu.toml"), manifest).unwrap();
            fs::write(dest.join(file), contents).unwrap();
            lock.push_str(&format!("\n[packages.{name}]\nurl = \"https://github.com/example/{name}.git\"\n\
                revision = \"{}\"\nsha256 = \"{object}\"\n", &object[..40]));
        }
        lock.push_str("\n[edges.leaf]\n\n[edges.sample]\nleaf = \"../leaf\"\n");
        fs::write(dir.join("Kamotsu.sources.lock"), lock).unwrap();
    }
    let pair = Pair::empty("pinned-transitive");
    snapshot(&pair.old, "pub const LEAF: u8 = 1;");
    copy_dir(&pair.old, &pair.new);
    let issued = pair.issue("compatible");
    let projected = verdict(&pair.run(&pair.old, &pair.new, &["--subject", "sample", "--cert-dir", "certificates"], false), "compatible");
    assert_eq!(projected["certificate"], issued["certificate"]);
    let file = pair.path(&issued);
    assert_eq!(verdict(&pair.replay(&file), "compatible")["certificate"], issued["certificate"]);
    snapshot(&pair.new, "pub const LEAF: u8 = 1; // new source");
    rejected(pair.replay(&file));
    let moved = pair.issue("compatible");
    assert_ne!(issued["to"], moved["to"]);
    assert_eq!(issued["from"], moved["from"]);
}

/// Paths on the command line start at the invocation directory. Only the default
/// certificate directory belongs to CONTROL, which can be an otherwise empty directory.
fn independent_control(pair: &Pair, issued: &Path) {
    let control = pair.tmp.path().join("control");
    fs::create_dir(&control).unwrap();
    let invoke = |extra: &[&str]| {
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_kamotsu"))
            .current_dir(pair.tmp.path())
            .args(["--package", "control", "--message-format", "json", "compat", "--from", "old", "--to", "new"])
            .args(extra)
            .env("KAMOTSU_EVIDENCE_CACHE", "off")
            .env("GIT_ALLOW_PROTOCOL", "file")
            .output().unwrap();
        assert!(out.status.success(), "{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        String::from_utf8(out.stdout).unwrap().lines()
            .filter_map(|line| serde_json::from_str::<Value>(line).ok())
            .find(|r| r["kind"] == "compat").unwrap()
    };
    let msg = invoke(&[]);
    let subdir = issued.strip_prefix(pair.tmp.path().join("certificates")).unwrap();
    let stored = control.join("target/kamotsu/compat/v1").join(subdir);
    assert_eq!(fs::read(&stored).unwrap(), fs::read(issued).unwrap());
    let relative = stored.strip_prefix(pair.tmp.path()).unwrap();
    let replay = invoke(&["--replay", relative.to_str().unwrap()]);
    assert_eq!(msg["certificate"], replay["certificate"]);
    assert_eq!(replay["replayed"], true);
}

#[test]
fn certificate_cannot_move() {
    let body = "pub fn read(x: u8) -> u8 { x }";
    let decl = "pub fn read(x: u8) -> u8 ensures result == x; example read(0) == 0; example read(1) != 2;";
    let pair = Pair::library("certificate", body, body);
    pair.specs(decl, &format!("// new closure\n{decl}"));
    let msg = pair.issue("compatible");
    let file = pair.path(&msg);
    let rec = pair.record(&msg);
    independent_control(&pair, &file);
    rejected(pair.run(&pair.new, &pair.old, &["--replay", file.to_str().unwrap()], true));
    for field in ["baseline", "schema", "toolchain", "narrowed", "added_modules", "bases"] {
        let mut modified = rec.clone();
        match field {
            "baseline" => modified[field] = json!(format!("sha256:{}", "a".repeat(64))),
            "schema" => modified[field] = json!("makoto.compat-certificate.v2"),
            "toolchain" => modified[field]["build"] = json!(format!("sha256:{}", "b".repeat(64))),
            "bases" => modified[field]["old"] = json!(format!("sha256:{}", "c".repeat(64))),
            _ => modified[field] = json!(["forged"]),
        }
        rejected(pair.replay(&forged(&file, &modified)));
    }
    let mut modified = rec.clone();
    modified["unexpected"] = json!("extra field");
    rejected(pair.replay(&forged(&file, &modified)));
    for mode in ["omit", "duplicate", "reorder", "proof"] {
        let mut modified = rec.clone();
        let rows = modified["goals"].as_array_mut().unwrap();
        assert!(rows.len() > 1);
        match mode {
            "omit" => { rows.remove(0); }
            "duplicate" => rows.insert(0, rows[0].clone()),
            "reorder" => rows.swap(0, 1),
            _ => {
                // Genuine evidence of another goal, with its correct evidence digest.
                rows[0][3] = rows.iter().find(|r| r[3] != rows[0][3]).unwrap()[3].clone();
            }
        }
        rejected(pair.replay(&forged(&file, &modified)));
    }
    let bytes = fs::read(&file).unwrap();
    fs::write(&file, [bytes.as_slice(), b"\n"].concat()).unwrap();
    rejected(pair.replay(&file));
    fs::write(&file, bytes).unwrap();
    let evidence = file.parent().unwrap().join("evidence");
    let first = fs::read_dir(&evidence).unwrap().next().unwrap().unwrap().path();
    let original = fs::read(&first).unwrap();
    fs::remove_file(&first).unwrap();
    rejected(pair.replay(&file));
    fs::write(&first, &original).unwrap();
    fs::write(evidence.join(digest(DigestKind::Evidence, b"unused").to_hex()), b"unused").unwrap();
    rejected(pair.replay(&file));

    let src = "pub spec fn rate(x: int) -> int { x }";
    let semantic_pair = Pair::library("changed-binding", src, &src.replace("{ x }", "{ x + 1 }"));
    let semantic_msg = semantic_pair.issue("incompatible");
    let path = semantic_pair.path(&semantic_msg);
    let mut modified = semantic_pair.record(&semantic_msg);
    assert_eq!(semantic(&modified, "spec_equality"), [json!("0")]);
    modified["break"]["bindings"] = json!(["1"]);
    rejected(semantic_pair.replay(&forged(&path, &modified)));

    // A semantic red requires NEW's specifications, independently of the source
    // policy NEW would have to satisfy for a green certificate.
    fs::write(semantic_pair.new.join("Kotowari.toml"), "[policy]\nminimum_stage = 'S3'\n").unwrap();
    assert_eq!(semantic(&semantic_pair.checked("incompatible"), "spec_equality"), [json!("0")]);
    fs::write(semantic_pair.new.join("src/api.mkt"), src).unwrap();
    let unmet = semantic_pair.issue("unknown");
    assert!(unmet["open"].as_array().unwrap().iter().any(|o| o["reason"].as_str().unwrap().contains("S3")), "{unmet}");

    for flags in [
        vec!["--replace", "sample=elsewhere"],
        vec!["--workspace"],
        vec!["--expect-plan", "unreviewed"],
        vec!["--replay", file.to_str().unwrap(), "--cert-dir", "conflicting"],
    ] {
        let usage = pair.run(&pair.old, &pair.new, &flags, false);
        assert!(usage.code == 2 && usage.record("compat").is_none(), "{}", usage.summary());
    }
    let absent = pair.run(&pair.old, Path::new("absent"), &[], false);
    assert!(absent.code == 1 && absent.has_error("K0010") && absent.record("compat").is_none(), "{}", absent.summary());
    fs::write(pair.new.join("src/api.mkt"), "pub fn unclosed(").unwrap();
    let untyped = pair.run(&pair.old, &pair.new, &[], false);
    assert!(untyped.code == 1 && untyped.has_error("K0010") && untyped.record("compat").is_none(), "{}", untyped.summary());
    fs::write(pair.new.join("src/api.mkt"), body).unwrap();
    fs::write(pair.new.join("Kamotsu.toml"), LIBRARY.replace("'sample'", "'other'")).unwrap();
    let different = pair.run(&pair.old, &pair.new, &[], false);
    assert!(different.code == 1 && different.has_error("K0011") && different.record("compat").is_none(), "{}", different.summary());

    pinned_replay_control();
}
