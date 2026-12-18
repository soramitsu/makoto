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

    fn library_02(label: &str, old: &str, new: &str) -> Self {
        let pair = Self::library(label, old, new);
        for dir in [&pair.old, &pair.new] {
            edit(&dir.join("Kamotsu.toml"), "makoto = '0.1.0'", "makoto = '0.2.0'");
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

fn check_02_profile(rec: &Value) {
    assert_eq!(rec["toolchain"]["saniwa_profile"], "makoto-linear/4");
    assert_eq!(rec["toolchain"]["kernel"]["version"], "4");
    assert_eq!(rec["toolchain"]["ukehi_rules"], 2);
}

#[test]
fn closed_test_comparison_requires_the_same_rules_on_both_sides() {
    let source = "pub type Pair = (u8, bool);";
    let pair = Pair::library_02("closed-test-compat", source, source);
    for (dir, profile) in [(&pair.old, "makoto-linear/4"), (&pair.new, "makoto-linear/5")] {
        edit(&dir.join("Kamotsu.toml"), "[toolchain]", &format!("[toolchain]\nproof_profile = '{profile}'"));
    }
    for (from, to) in [(&pair.old, &pair.new), (&pair.new, &pair.old)] {
        let msg = verdict(&pair.run(from, to, &[], false), "unknown");
        assert!(msg["open"][0]["reason"].as_str().unwrap().contains("different Ukehi rule versions"), "{msg}");
    }
    edit(&pair.old.join("Kamotsu.toml"), "makoto-linear/4", "makoto-linear/5");
    let same = pair.checked("compatible");
    assert_eq!(same["toolchain"]["saniwa_profile"], "makoto-linear/5");
    assert_eq!(same["toolchain"]["ukehi_rules"], 3);
}

#[test]
fn services_fees_tuple_examples_replay_and_export_loss_is_a_break() {
    let pair = Pair::empty("fees-compat");
    for dest in [&pair.old, &pair.new] {
        copy_package(&common::repo().join("examples/0.2/fees"), dest);
    }
    let rec = pair.checked("compatible");
    check_02_profile(&rec);
    let rows = rec["goals"].as_array().unwrap();
    for side in ["old", "new"] {
        assert!(rows.iter().any(|row| row[0] == side && row[1].as_str().unwrap().contains("fees::amounts")));
    }
    edit(&pair.new.join("src/fees.spec.mkt"), "pub spec fn over(", "spec fn over(");
    let red = pair.checked("incompatible");
    check_02_profile(&red);
    assert_eq!(red["break"]["rule"], "public");
}

#[test]
fn services_synthetic_and_payload_types_remain_in_the_public_surface() {
    for (src, before, after, rule) in [
        ("pub type Pair = (u8, bool);", "u8", "u16", "alias-target"),
        ("pub type Outcome = Result<(u8, bool), u32>;", "u32", "u64", "alias-target"),
        ("pub enum Event { Start, End(u8) }", "u8", "u16", "variant-type/End/0"),
        ("pub enum Event { Start, End { count: u8 } }", "count", "total", "variant-layout/End"),
    ] {
        let pair = Pair::library_02("services-types", src, src);
        check_02_profile(&pair.checked("compatible"));
        edit(&pair.new.join("src/api.mkt"), before, after);
        let red = pair.checked("incompatible");
        assert_eq!(red["break"]["rule"], rule);
    }
}

#[test]
fn services_changed_contract_uses_the_same_rules_for_comparison_and_refutation() {
    let pair = Pair::library_02("services-contract", "pub fn pick() -> u8 { 1 }", "pub fn pick() -> u8 { 2 }");
    let old = "pub fn pick() -> u8 ensures result == 1; example pick() admits 1; example pick() forbids 0;";
    pair.specs(old, &old.replace('1', "2"));
    let red = pair.checked("incompatible");
    check_02_profile(&red);
    assert!(red["goals"].as_array().unwrap().iter().any(|row| row[0] == "refutation"));

    edit(&pair.new.join("Kamotsu.toml"), "makoto = '0.2.0'", "makoto = '0.1.0'");
    pair.issue("unknown");
}

#[test]
fn oversized_record_is_rejected_before_json_decoding() {
    let src = "pub const K: u8 = 1;";
    let pair = Pair::library("record-limit", src, src);
    let path = pair.path(&pair.issue("compatible"));
    // An invalid, sparse record; the size diagnostic must win over JSON decoding.
    fs::File::create(&path).unwrap().set_len(8 * 1024 * 1024 + 1).unwrap();
    let run = pair.replay(&path);
    assert!(run.messages_of("K0211").iter().any(|s|
        s.contains("record.json exceeds the 8388608-byte limit")), "{}", run.summary());
    rejected(run);
}

#[test]
fn decimal_binding_limit_precedes_native_replay() {
    let src = "spec fn helper(x: int) -> int { x }\npub spec fn rate(x: int) -> int { helper(x) }";
    let pair = Pair::library("binding-limit", src, &src.replace("{ x }", "{ x + 1 }"));
    let msg = pair.issue("incompatible");
    let mut rec = pair.record(&msg);
    assert_eq!(semantic(&rec, "spec_equality"), [json!("0")]);
    for (digits, reason) in [
        (1024, "native evidence does not match the regenerated profile, base or obligation"),
        (1025, "decimal binding exceeds the 1024-digit limit"),
    ] {
        rec["break"]["bindings"] = json!(["9".repeat(digits)]);
        let run = pair.replay(&forged(&pair.path(&msg), &rec));
        assert!(run.messages_of("K0211").iter().any(|s| s.contains(reason)), "{}", run.summary());
        rejected(run);
    }
}

#[test]
fn conflicting_certificate_directory_names_the_remedy() {
    let src = "pub const K: u8 = 1;";
    let pair = Pair::library("certificate-conflict", src, src);
    let msg = pair.issue("compatible");
    let path = pair.path(&msg);
    let dir = path.parent().unwrap();
    fs::write(dir.join(".DS_Store"), []).unwrap();
    let replay = pair.replay(&path);
    assert!(replay.messages_of("K0211").iter().any(|s| s.contains("extra certificate directory entry")),
        "{}", replay.summary());
    rejected(replay);
    let store = pair.tmp.path().join("certificates");
    let issue = pair.run(&pair.old, &pair.new, &["--cert-dir", store.to_str().unwrap()], false);
    assert_eq!(issue.code, 3, "{}", issue.summary());
    assert!(issue.messages_of("K0306").iter().any(|s|
        s.contains(dir.to_str().unwrap()) && s.contains("Remove that directory")), "{}", issue.summary());
    assert!(dir.join(".DS_Store").is_file());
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

// Look up the actual rule behind each comparison id. Outcome, its definedness guards
// and the optional equivalence can all carry the same postcondition class in the record.
fn function_entries(pair: &Pair, name: &str) -> Vec<ukehi::compat::Entry> {
    use ukehi::compat::{build, Request, Subject};
    let old = kamotsu::load(&pair.old).unwrap();
    let new = kamotsu::load(&pair.new).unwrap();
    let subject = |pkg: &kamotsu::Package| {
        let index = pkg.program().fns.iter().position(|f| f.name.module == "api" && f.name.name == name).unwrap();
        Subject::Function(makoto_core::FnId(index as u32))
    };
    let owners = std::collections::BTreeMap::from([("api".into(), "sample".into()), ("main".into(), "sample".into())]);
    let req = Request { key: ("sample".into(), "api".into(), name.into(), "fn".into()), slot: None,
        old: subject(&old), new: subject(&new) };
    let ctx = build(old.program(), &owners, new.program(), &owners, &[req]).unwrap();
    assert!(ctx.unknown.is_empty(), "{:?}", ctx.unknown);
    ctx.entries
}

#[test]
fn pick_replays_old_observation() {
    let body = "pub fn pick() -> u8 { 1 }";
    let pair = Pair::library("pick", body, body);
    let old = "pub fn pick() -> u8 ensures result == 0 || result == 1;\nexample pick() == 0;\nexample pick() != 2;";
    pair.specs(old, &old.replace("result == 0 || result == 1", "result == 1").replace("pick() == 0", "pick() == 1"));
    let red = pair.checked("incompatible");
    assert!(semantic(&red, "sealed_example").is_empty());
    assert_eq!(red["break"]["item"], "sample/api::@example1");

    // Keep the very same narrowing, with a sealed observation admitted by both sides.
    let kept = old.replace("pick() == 0", "pick() == 1");
    pair.specs(&kept, &kept.replace("result == 0 || result == 1", "result == 1"));
    let green = pair.checked("compatible");
    let goals = green["goals"].as_array().unwrap();
    let entries = function_entries(&pair, "pick");
    for rule in [ukehi::compat::Rule::Precondition, ukehi::compat::Rule::Outcome] {
        let mut required = entries.iter().filter(|entry| entry.rule == rule).peekable();
        assert!(required.peek().is_some(), "missing {rule:?} comparison");
        for entry in required {
            assert!(goals.iter().any(|row| row[0] == "comparison" && row[1] == entry.id), "{}", entry.id);
        }
    }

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
    let message = pair.issue("incompatible");
    assert_eq!(semantic(&pair.record(&message), "precondition"), [json!("0")]);
    let replay = verdict(&pair.replay(&pair.path(&message)), "incompatible");
    assert_eq!(replay["counterexample"], message["counterexample"]);
    assert_eq!(replay["counterexample"]["new_clause"], "requires k > 0");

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
            // The one shared binding is also its final value. Alter it in place to
            // violate the precondition. A distinct final shared value has no wire slot.
            for (bindings, reason) in [
                (json!([w[0], w[1], w[2], w[0]]), "evidence does not match"), // satisfies OLD too
                (json!(["256", w[1], w[2], w[3]]), "integer out of range for u8"),
                (json!([w[3], w[1], w[2], w[0]]), "evidence does not match"), // entry/final swapped
                (json!([w[0], "0", w[2], w[3]]), "evidence does not match"), // altered shared entry
            ] {
                let mut modified = rec.clone();
                modified["break"]["bindings"] = bindings;
                let run = pair.replay(&forged(&path, &modified));
                assert!(run.messages_of("K0211").iter().any(|m| m.contains(reason)), "{}", run.summary());
                rejected(run);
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
    let mut changed = w.clone();
    let final_slice = changed[2].as_array_mut().unwrap();
    assert_eq!(w[0].as_array().unwrap().len(), final_slice.len());
    final_slice.push(json!("0"));
    rec["break"]["bindings"] = json!(changed);
    let run = pair.replay(&forged(&path, &rec));
    assert!(run.messages_of("K0211").iter().any(|m| m.contains("length")), "{}", run.summary());
    rejected(run);
}

#[test]
fn comparison_search_exhausted() {
    // The one unsigned solution a = 1111 is outside both sources' seed pools.
    let head = "pub fn f(a: u64, b: u64, c: u64, d: u64, e: u64) -> u64";
    let body = format!("{head} {{ 0 }}");
    let spec = format!("{head} ensures result == 0;\n\
        example f(0, 0, 0, 0, 0) == 0; example f(0, 0, 0, 0, 0) != 1;");
    let pair = Pair::library("search-exhausted", &body, &body);
    pair.specs(&spec, &spec.replace("ensures", "requires a * a != 1234321 ensures"));
    let msg = pair.issue("unknown");
    let open = msg["open"].as_array().unwrap();
    assert!(open.iter().any(|row| row["item"] == "sample/api::f" && row["rule"] == "precondition"
        && row["goal"].as_str().is_some_and(|s| s.contains("::f#d.precondition."))
        && row["reason"].as_str().unwrap().contains("Bounded search found no replayed counterexample")), "{msg}");
    assert!(!pair.tmp.path().join("certificates").exists());
}

#[test]
fn semantic_break_needs_qualification() {
    let old = "pub spec fn rate(x: int) -> int { x }";
    let new = "pub spec fn rate(x: int) -> int { x + 1 }";
    for (label, old_extra, new_extra, item, reason) in [
        ("old-row", "fn bad() -> u8 ensures result == 1 { 0 }", "", "api::bad", "old failed qualification"),
        ("new-ledger", "", "fn sneaky() { assume false; }", "sample", "assumption ledger"),
        ("new-spec-row", "", "spec fn bad(x: int) -> int { 1 / x }", "api::bad", "new failed qualification"),
    ] {
        let pair = Pair::library(label, &format!("{old}\n{old_extra}"), &format!("{new}\n{new_extra}"));
        let msg = pair.issue("unknown");
        assert!(msg["open"].as_array().unwrap().iter().any(|row| row["item"] == item && row["rule"] == "qualification"
            && row["reason"].as_str().unwrap().contains(reason)), "{msg}");
    }
}

#[test]
fn structural_break_precedes_semantic_change() {
    let old = "pub const K: u8 = 1; pub spec fn rate(x: int) -> int { x }";
    let new = "pub spec fn rate(x: int) -> int { x + 1 }";
    let pair = Pair::library("break-order", old, new);
    let record = pair.checked("incompatible");
    assert_eq!(record["break"]["rule"], "removed");
    assert_eq!(record["break"]["item"], "sample/api::K");
    assert_eq!(record["goals"], json!([]));

    fs::write(pair.old.join("src/api.mkt"), format!("{old}\nfn bad() -> u8 ensures result == 1 {{ 0 }}")).unwrap();
    let check = common::kamotsu_without_lean(&pair.old, &["check"]);
    assert!(check.messages_of("K0201").iter().any(|m| m.contains("api::bad")), "{}", check.summary());
    let unqualified = pair.checked("incompatible");
    assert_eq!(unqualified["break"], record["break"]);
    assert_eq!(unqualified["goals"], json!([]));
}

#[test]
fn auxiliary_rows_and_narrowing_on_replay() {
    use ukehi::compat::Rule;
    let body = "pub fn pick() -> u8 { 1 }";
    let old = "spec fn admitted(x: u8) -> bool requires x > 0 { true }\n\
        pub fn pick() -> u8 ensures result == 1 ensures admitted(result);\n\
        example pick() == 1; example pick() != 2;";
    let pair = Pair::library("auxiliary", body, body);
    pair.specs(old, &old.replace("ensures admitted(result);", "ensures admitted(result) ensures true;"));
    let msg = pair.issue("compatible");
    let file = pair.path(&msg);
    let mut rec = pair.record(&msg);
    assert_eq!(rec["narrowed"], json!([]));
    let entries = function_entries(&pair, "pick");
    let goals = rec["goals"].as_array().unwrap();
    for (rule, spelling) in [(Rule::Definedness, "definedness"), (Rule::EnsuresEquivalence, "ensures_equivalence")] {
        let entry = entries.iter().find(|e| e.rule == rule).unwrap();
        assert!(goals.iter().any(|r| r[0] == "comparison" && r[1] == entry.id));
        let mut fake = rec.clone();
        fake["verdict"] = json!("incompatible");
        fake["break"] = json!({"item": "sample/api::pick", "rule": spelling, "goal": entry.id,
            "bindings": vec!["1"; entry.binders.len()]});
        let run = pair.replay(&forged(&file, &fake));
        assert!(run.messages_of("K0211").iter().any(|m| m.contains("unknown public preservation goal")), "{}", run.summary());
        rejected(run);
    }

    let equivalence: std::collections::BTreeSet<_> = entries.iter().filter(|e| e.rule == Rule::EnsuresEquivalence)
        .map(|e| e.id.as_str()).collect();
    assert!(equivalence.len() > 1); // includes definedness of admitted(result) and the equivalence itself
    let rows = rec["goals"].as_array_mut().unwrap();
    let full = rows.len();
    rows.retain(|r| r[0] != "comparison" || !equivalence.contains(r[1].as_str().unwrap()));
    assert_eq!(full - rows.len(), equivalence.len());
    rec["narrowed"] = json!(["sample/api::pick"]);
    let replay = verdict(&pair.replay(&forged(&file, &rec)), "compatible");
    assert_eq!(replay["replayed"], true);
    assert_eq!(replay["narrowed"], json!(["sample/api::pick"]));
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

#[test]
fn a_client_can_name_a_module_with_only_private_items() {
    let api = "pub const K: u8 = 1;";
    let pair = Pair::library("private-module", api, api);
    fs::write(pair.old.join("Kamotsu.toml"), LIBRARY.replace("['api']", "['api', 'internal']")).unwrap();
    fs::write(pair.old.join("src/internal.mkt"), "fn helper() -> u8 { 1 }").unwrap();
    let main = "mod internal; fn main() {}";
    let old = check_consumer(&pair, "old", main, "", None);
    assert_eq!(old.code, 0, "{}", old.summary());
    let new = check_consumer(&pair, "new", main, "", None);
    assert!(new.code == 1 && new.has_error("E0305"), "{}", new.summary());
    let record = pair.checked("incompatible");
    assert_eq!(record["break"], json!({
        "item":"sample/module/internal", "rule":"module-owner", "old":"sample", "new":"absent"
    }));
    assert_eq!(record["goals"], json!([]));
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
    let canonical = fs::read_to_string(&file).unwrap();
    let rest = canonical.strip_prefix(r#"{"added_modules":[],"#).unwrap().strip_suffix('}').unwrap();
    for bytes in [
        format!("{canonical}\n"),
        canonical.replacen(':', ": ", 1),
        format!(r#"{{"added_modules":[],"added_modules":[],{rest}}}"#),
        format!(r#"{{{rest},"added_modules":[]}}"#),
    ] {
        // Each still represents the genuine record under an ordinary JSON decoder.
        assert_eq!(serde_json::from_str::<Value>(&bytes).unwrap(), rec);
        fs::write(&file, bytes).unwrap();
        let run = pair.replay(&file);
        assert!(run.messages_of("K0211").iter().any(|m| m.contains("canonical form")), "{}", run.summary());
        rejected(run);
    }
    fs::write(&file, canonical).unwrap();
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

/// Check an actual binary client against either library with the embedded prover.
fn check_consumer(pair: &Pair, dependency: &str, main: &str, manifest_extra: &str, policy: Option<&str>) -> Run {
    let client = pair.tmp.path().join(format!("consumer-{dependency}"));
    fs::create_dir_all(client.join("src")).unwrap();
    let manifest = format!("[package]\nname='consumer'\nversion='1.0.0'\nedition='2027'\n\
        [toolchain]\nmakoto='0.1.0'\n[dependencies]\nsample={{path='../{dependency}'}}\n{manifest_extra}");
    fs::write(client.join("Kamotsu.toml"), manifest).unwrap();
    fs::write(client.join("src/main.mkt"), main).unwrap();
    if let Some(text) = policy { fs::write(client.join("Kotowari.toml"), text).unwrap(); }
    common::kamotsu_without_lean(&client, &["check"])
}

const F_BODY: &str = "pub fn f() -> u8 { 1 }";
const F_SPEC: &str = "pub fn f() -> u8 ensures result >= 1;\n\
    example f() == 1; example f() == 2; example f() != 0;";
const G_BODY: &str = "pub fn g() -> u8 { 2 }";
const G_SPEC: &str = "pub fn g() -> u8 ensures result >= 2; example g() == 2; example g() != 1;";

#[test]
fn added_function_must_meet_the_client_example_floor() {
    let pair = Pair::library("client-minima", F_BODY, &format!("{F_BODY}\n{G_BODY}"));
    pair.specs(F_SPEC, &format!("{F_SPEC}\n{G_SPEC}"));
    let client_policy = Some("[specification]\npositive_examples=2\nnegative_examples=1\n");
    let check = |dep| check_consumer(&pair, dep, "fn main() { let x: u8 = api::f(); }", "", client_policy);
    let before = check("old");
    assert_eq!(before.code, 0, "{}", before.summary());
    let after = check("new");
    assert!(after.code == 1 && after.has_error("O0913") && after.summary().contains("api::g"), "{}", after.summary());
    let m = pair.issue("unknown");
    let row = &m["open"][0];
    assert_eq!(row["item"], "api::g", "{row}");
    assert!(row["reason"].as_str().unwrap().contains("policy requires 2"), "{row}");
    assert!(!pair.tmp.path().join("certificates").exists());

    pair.specs(F_SPEC, &format!("{F_SPEC}\n{G_SPEC} example g() == 3;"));
    let after = check("new");
    assert_eq!(after.code, 0, "{}", after.summary());
    pair.checked("compatible");
}

#[test]
fn negative_floor_includes_only_non_exempt_records() {
    let old = format!("{F_SPEC} example f() != 0;\n pub fn unit(); example unit();");
    let body = format!("{F_BODY}\npub fn unit() {{}}");
    let pair = Pair::library("negative-minima", &body, &format!("{body}\n{G_BODY}"));
    pair.specs(&old, &format!("{old}\n{G_SPEC} example g() == 3;"));
    let m = pair.issue("unknown");
    let row = &m["open"][0];
    assert_eq!(row["item"], "api::g", "{row}");
    assert!(row["reason"].as_str().unwrap().contains("1 proved negative example(s); the policy requires 2"), "{row}");

    // Even an all-exempt OLD has an unbounded negative floor.
    let pair = Pair::library("unbounded-negative", "pub fn unit() {}", &format!("pub fn unit() {{}}\n{G_BODY}"));
    let unit = "pub fn unit(); example unit();";
    pair.specs(unit, &format!("{unit}\n{G_SPEC}"));
    let m = pair.issue("unknown");
    assert_eq!(m["open"][0]["item"], "api::g", "{m}");
    assert!(m["open"][0]["reason"].as_str().unwrap().contains("finite negative example count; OLD's floor is unbounded"), "{m}");
}

#[test]
fn newly_regular_outside_and_first_public_function() {
    let test = format!("{F_BODY}\n#[test]\npub fn t() {{}}");
    let regular = format!("{F_BODY}\npub fn t() {{}}");
    let pair = Pair::library("test-to-regular", &test, &regular);
    pair.specs(F_SPEC, &format!("{F_SPEC}\npub fn t();"));
    let m = pair.issue("unknown");
    assert!(m["open"][0]["reason"].as_str().unwrap().contains("api::t` has 0 proved positive"), "{m}");
    // One example satisfies NEW's own policy but falls short of OLD's floor.
    pair.specs(F_SPEC, &format!("{F_SPEC}\npub fn t(); example t();"));
    let m = pair.issue("unknown");
    assert_eq!(m["open"][0]["item"], "api::t", "{m}");
    assert!(m["open"][0]["reason"].as_str().unwrap().contains("policy requires 2"), "{m}");

    let pair = Pair::library("unsealed", F_BODY, &format!("{F_BODY}\n{G_BODY}"));
    pair.specs(F_SPEC, F_SPEC);
    let m = pair.issue("unknown");
    assert!(m["open"][0]["reason"].as_str().unwrap().contains("api::g` is not declared in a .spec.mkt file"), "{m}");

    let pair = Pair::library("first-export", "", G_BODY);
    pair.specs("", G_SPEC);
    let m = pair.issue("unknown");
    assert_eq!(m["open"][0]["item"], "api::g", "{m}");
    assert!(m["open"][0]["reason"].as_str().unwrap().contains("finite positive example count; OLD's floor is unbounded"), "{m}");
}

#[test]
fn a_private_host_use_reaches_the_clients_capability_check() {
    let pair = Pair::library("private-io", "", "fn log() uses io { println(); }");
    // Grant io to the library on both sides, so only its private declaration changes.
    for dir in [&pair.old, &pair.new] {
        fs::write(dir.join("Kamotsu.toml"), format!("{LIBRARY}\n[capabilities]\nio=true\n")).unwrap();
    }
    let check = |dep| check_consumer(&pair, dep, "fn main() {}", "", None);
    let old = check("old");
    assert_eq!(old.code, 0, "{}", old.summary());
    let new = check("new");
    assert!(new.code == 1 && new.has_error("E0701") && new.summary().contains("api::log"), "{}", new.summary());
    let record = pair.checked("incompatible");
    assert_eq!(record["break"]["rule"], "declared-effects", "{record}");
}

#[test]
fn a_parallelizable_loop_preserves_the_clients_sequential_source_policy() {
    // The scheduler reserves parallel dispatch for maps with at least 16 operations.
    let operations = " +% value".repeat(16);
    let body = format!("fn transform(out: &mut [u8], value: u8) {{\n\
        let mut i = 0usize;\n\
        while i < out.len() invariant i <= out.len() decreases out.len() - i {{\n\
            out[i] = out[i]{operations}; i += 1;\n\
        }}\n}}");
    let source = format!("{body}\nfn main() {{}}");
    let checked = makoto_front::check_package(&[("src/main.mkt", source.as_bytes())],
        &makoto_front::Options { package: "loop".into(), granted: None }).unwrap();
    let c = makoto_cgen::emit_c(&checked.program, makoto_cgen::Mode::Release).unwrap();
    assert!(c.contains("mk_parallel_apply(out, in, count,"));

    let pair = Pair::library("sequential-source", "", &body);
    for dep in ["old", "new"] {
        let client = check_consumer(&pair, dep, "fn main() {}", "[verification]\nconcurrency_safety='required'\n", None);
        assert_eq!(client.code, 0, "{}", client.summary());
    }
    pair.checked("compatible");
}

#[test]
fn finite_contract_cases_may_be_extended_but_preserve_the_previous_guarantees() {
    let body = "pub fn pick(x: u8) -> u8 { 7 }";
    let old = r#"#[contract_cases("(2) => (7)")] pub fn pick(x: u8) -> u8 ensures result == 7;
        example pick(2) admits 7; example pick(2) forbids 0;"#;
    let more = old.replace("(2) => (7)", r#"(3) => (7)", "(2) => (7)"#);
    let pair = Pair::library_02("more-cases", body, body);
    pair.specs(old, &more);
    pair.checked("compatible");
    pair.specs(&more, old);
    assert_eq!(pair.checked("incompatible")["break"]["rule"], "contract-cases");

    let body = "pub fn pick(p: Pair) -> u8 { 7 }";
    let pair = Pair::library_02("moved-field", body, body);
    let before = r#"pub struct Pair { pub x: u8, pub y: u8 }
        #[contract_cases("((1,2)) => (7)")] pub fn pick(p: Pair) -> u8 ensures result == 7;
        example pick(Pair { x: 1, y: 2 }) admits 7;
        example pick(Pair { x: 1, y: 2 }) forbids 0;"#;
    pair.specs(before, &before.replace("x: u8, pub y", "y: u8, pub x"));
    assert_eq!(pair.checked("incompatible")["break"]["rule"], "contract-case-layout");
}
