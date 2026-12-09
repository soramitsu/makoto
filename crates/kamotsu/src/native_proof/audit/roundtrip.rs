//! The independent audit drivers exchange files with libtest observers.
//! Run each observer in a child so its environment cannot leak into other tests.
use super::*;
use crate::native::WorkDir;
use makoto_base::{digest, DigestKind};
use std::process::Command;

#[test]
fn exported_syntax_inventory_and_receipt_agree_on_a_replayed_goal() {
    let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
    let root = tmp.path();
    let pkg = root.join("pkg");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(
        pkg.join("Kamotsu.toml"),
        include_str!("../../../../../examples/transfer/Kamotsu.toml"),
    )
    .unwrap();
    fs::write(
        pkg.join("src/main.mkt"),
        "fn f(n:u8) requires n < 10 { assert n <= 9; } fn main() {}\n",
    )
    .unwrap();
    let id = "main::f#s0.assert.1";
    let statement="∀ (x0_n : Int),\n  (h1 : ((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (255 : Int))) →\n  (h2 : x0_n < (10 : Int)) →\n  x0_n ≤ (9 : Int)";
    let evidence = root.join("proof");
    let archive = root.join("receipt.json");
    let names = root.join("ids.json");
    fs::write(&names, json!([id]).to_string()).unwrap();
    let run = |observer: &str, ok: bool| {
        let trace = root.join(observer);
        if trace.exists() {
            fs::remove_file(&trace).unwrap();
        }
        let out = Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "--ignored",
                &format!("native_proof::audit::{observer}"),
            ])
            .env("MAKOTO_AUDIT_PACKAGE", &pkg)
            .env("MAKOTO_AUDIT_GOAL", id)
            .env("MAKOTO_AUDIT_GOALS", &names)
            .env("MAKOTO_AUDIT_SELECTOR", "direct")
            .env("MAKOTO_AUDIT_TRACE", &trace)
            .env("MAKOTO_AUDIT_EVIDENCE", &evidence)
            .env("MAKOTO_AUDIT_ARCHIVE", &archive)
            .output()
            .unwrap();
        assert_eq!(out.status.success(), ok, "{observer}: {out:?}");
        if ok {
            serde_json::from_slice::<Value>(&fs::read(trace).unwrap()).unwrap()
        } else {
            assert!(!trace.exists() || fs::read(trace).unwrap().is_empty());
            Value::Null
        }
    };
    let syntax = run("export_statement_syntax", true);
    let inventory = run("export_identity_inventory", true);
    let replay = run("export", true);
    let goal = &syntax["goals"][0];
    assert_eq!(goal[0], id);
    assert_eq!(goal[4], statement);
    assert_eq!(goal[5], json!(["x0_n"]));
    assert_eq!(
        goal[3],
        json!(["Infix", "Le", ["Var", goal[1][0][0][0]], ["Int", "9"]])
    );
    assert_eq!(inventory["statements"], json!([[id, statement]]));
    assert_eq!(inventory["selected"]["claim"], goal[3]);
    assert_eq!(inventory["selections"][id]["matrices"], replay["branches"]);
    assert_eq!(replay["statement"], statement);
    assert_eq!(replay["definitions"], syntax["definitions"]);
    let bytes = fs::read(&evidence).unwrap();
    let hash = digest(DigestKind::Evidence, &bytes);
    let kernel = super::super::identity().kernel.build;
    let entry = json!({"id":id,"goal":replay["digest"],"evidence":hash});
    let envelope = json!({"toolchain":{"kernel":{"build":kernel}},"base":replay["expected"]["base"],"obligations":[entry]});
    fs::write(&archive, envelope.to_string()).unwrap();
    let dir = archive.with_extension("evidence");
    fs::create_dir(&dir).unwrap();
    let file = dir.join(hash.to_hex());
    fs::write(&file, &bytes).unwrap();
    let receipt = run("export_direct_receipts", true);
    assert_eq!(receipt["id"], id);
    assert_eq!(receipt["evidence"], json!(hash));
    assert_eq!(receipt["graph"]["branches"], replay["branches"]);
    assert!(receipt["graph"].get("goal").is_none());
    // A whitespace edit preserves the parsed certificate and changes the bytes.
    fs::write(&file, [bytes.as_slice(), b"\n"].concat()).unwrap();
    run("export_direct_receipts", false);
}
