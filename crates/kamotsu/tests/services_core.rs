//! The Core-level soundness fixtures of the services profile (`kotowari/09-services.md` §4):
//! S2-4, and the Core parts of S2-11, S2-14, S2-19 and S2-21, plus the proposed S2-43 and
//! S2-44. Each is a Core program that no front end of this toolchain would produce, built by
//! patching the Core of `tests/fixtures/services_core/base` (0.1 source, so the base loads
//! under every toolchain) as JSON, and each MUST be refused by the validator with the stated
//! code (ch. 03 §6.3). The validator is the trusted check that stands between any Core
//! producer and Ukehi, so it may not rely on the front end's restrictions: an unsound
//! validator that accepted these programs would hand Ukehi a program whose goals do not
//! describe its execution.
//!
//! Where a fixture has a control (the same program with the defect removed), the test checks
//! that the control is free of the stated code, so the refusal is for the stated reason and
//! not for a by-product of the patch.
//!
//! The base and S2-19 run today (`E0910` is a 0.1 check). The others use 0.2 Core
//! constructs and are ignored until lanes L0 (Core model) and L5 (validator) land.

mod common;
mod services_common;

use serde_json::{json, Value};
use std::path::PathBuf;

fn base_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/services_core/base")
}

/// The base program's Core, as JSON.
fn base() -> Value {
    let pkg = kamotsu::load(&base_dir()).unwrap_or_else(|e| panic!("base: {:?}", e.diagnostics.iter().map(|d| format!("{} {}", d.code, d.message)).collect::<Vec<_>>()));
    serde_json::to_value(pkg.program()).expect("Core serializes")
}

/// Validate a patched program; the diagnostic codes, empty when it validates.
fn codes(p: &Value) -> Vec<String> {
    let prog: makoto_core::Program = serde_json::from_value(p.clone()).unwrap_or_else(|e| panic!("the patched Core does not deserialize: {e}"));
    match makoto_validate::validate(&prog) {
        Ok(()) => Vec::new(),
        Err(d) => d.into_iter().map(|d| format!("{} {}", d.code, d.message)).collect(),
    }
}

fn refused_with(p: &Value, code: &str) {
    let got = codes(p);
    assert!(got.iter().any(|c| c.starts_with(code)), "expected {code}, got {got:?}");
}

fn free_of(p: &Value, code: &str) {
    let got = codes(p);
    assert!(!got.iter().any(|c| c.starts_with(code)), "the control must not raise {code}: {got:?}");
}

fn validates(p: &Value) {
    let got = codes(p);
    assert!(got.is_empty(), "the control must validate: {got:?}");
}

/// The index of `main::<name>` in `fns`.
fn fn_index(p: &Value, name: &str) -> usize {
    p["fns"]
        .as_array()
        .unwrap()
        .iter()
        .position(|f| f["name"]["module"] == "main" && f["name"]["name"] == name)
        .unwrap_or_else(|| panic!("no function main::{name}"))
}

fn span(p: &Value) -> Value {
    p["fns"][fn_index(p, "h")]["span"].clone()
}

/// An executable statement with a placeholder site (see [`renumber`]).
fn stmt(p: &Value, kind: Value) -> Value {
    json!({ "kind": kind, "site": 0, "span": span(p) })
}

/// Sites are dense from 0 in pre-order over a body (ch. 03 §3.1): renumber after a patch.
fn renumber(body: &mut Value) {
    fn walk(v: &mut Value, next: &mut u64) {
        match v {
            Value::Array(items) => {
                for i in items {
                    walk(i, next);
                }
            }
            Value::Object(map) => {
                if map.contains_key("kind") && map.contains_key("site") {
                    map.insert("site".to_string(), json!(*next));
                    *next += 1;
                    walk(map.get_mut("kind").unwrap(), next);
                } else {
                    for (_, x) in map.iter_mut() {
                        walk(x, next);
                    }
                }
            }
            _ => {}
        }
    }
    let mut next = 0;
    walk(body, &mut next);
}

/// A local of type `ty`, named `x<k>` in the source map.
fn local(p: &Value, k: usize, ty: Value, mutable: bool) -> Value {
    json!({ "ghost": false, "mutable": mutable, "origin": { "Source": { "name": format!("x{k}"), "shadow": 0 } }, "span": span(p), "ty": ty })
}

/// Append a function `main::<name>` built from `h`'s entry; returns its index.
fn add_fn(p: &mut Value, name: &str, params: &[(u32, &str)], locals: Vec<Value>, ret: Value, effects: &[&str], body: Vec<Value>) -> usize {
    let mut f = p["fns"][fn_index(p, "h")].clone();
    f["name"]["name"] = json!(name);
    f["params"] = json!(params.iter().map(|(l, m)| json!({ "local": l, "mode": m })).collect::<Vec<_>>());
    f["locals"] = json!(locals);
    f["ret"] = ret;
    f["effects"] = json!(effects);
    f["requires"] = json!([]);
    f["ensures"] = json!([]);
    f["decreases"] = json!([]);
    f["body"] = json!(body);
    renumber(&mut f["body"]);
    let fns = p["fns"].as_array_mut().unwrap();
    fns.push(f);
    fns.len() - 1
}

fn u64_ty() -> Value {
    json!({ "Int": "U64" })
}

fn box_u64() -> Value {
    json!({ "Box": { "Int": "U64" } })
}

fn ret_unit(p: &Value) -> Value {
    stmt(p, json!({ "Return": { "value": null } }))
}

fn place(local: u32, proj: Value) -> Value {
    json!({ "local": local, "proj": proj })
}

// ---- runs today ------------------------------------------------------------------------------

/// The base validates, and survives the JSON round trip unchanged.
#[test]
fn core_base_validates() {
    let p = base();
    validates(&p);
    let prog: makoto_core::Program = serde_json::from_value(p.clone()).unwrap();
    assert_eq!(serde_json::to_value(&prog).unwrap(), p);
}

/// S2-19, Core form (ch. 03 §6.3 `E0910`; D-176): after defunctionalisation, a call cycle
/// through a function value is an ordinary call cycle `f → g → f`. The front end refuses
/// the source with `E0740`; a Core producer that skipped that check must still be stopped
/// by the validator, or a total function would recurse without a measure.
#[test]
fn s2_19_core_call_cycle() {
    let mut p = base();
    let f = fn_index(&p, "f");
    let g = fn_index(&p, "g");
    // g's first statement is `m = h(n)`: make it `m = f(n)`.
    let call = &mut p["fns"][g]["body"][0]["kind"]["Call"];
    assert_eq!(call["callee"]["Fn"], json!(fn_index(&base(), "h")), "the base's g calls h");
    call["callee"]["Fn"] = json!(f);
    refused_with(&p, "E0910");
}

// ---- 0.2 Core ----------------------------------------------------------------------------------

/// S2-4 (ch. 03 §6.2 `VariantCheck`, §6.3 `E0920`): a `Proj::Variant(1)` read of an
/// `Option` with no dominating `VariantCheck`. An unsound validator would let Ukehi read
/// the payload of a `None` (S2-1 is the source form). The control inserts the check.
#[test]
#[ignore = "enabled by lane L5: variant provenance (E0920; also L0 Proj::Variant)"]
fn s2_04_variant_projection_without_check() {
    let mut p = base();
    let main = fn_index(&p, "main");
    let k = p["fns"][main]["locals"].as_array().unwrap().len();
    let l = local(&p, k, u64_ty(), false);
    p["fns"][main]["locals"].as_array_mut().unwrap().push(l);
    // `o` is local 0, `Some(5)`. Variant 1 of `Option` is `Some` (None = 0), and its
    // payload record has the one field 0.
    let read = stmt(&p, json!({ "Let": { "dst": k, "rv": { "Load": place(0, json!([{ "Variant": 1 }, { "Field": 0 }])) } } }));
    let body = p["fns"][main]["body"].as_array_mut().unwrap();
    let ret = body.len() - 1;
    body.insert(ret, read);
    let mut control = p.clone();
    renumber(&mut p["fns"][main]["body"]);
    refused_with(&p, "E0920");

    let check = stmt(&control, json!({ "VariantCheck": { "place": place(0, json!([])), "variant": 1 } }));
    let body = control["fns"][main]["body"].as_array_mut().unwrap();
    let at = body.len() - 2;
    body.insert(at, check);
    renumber(&mut control["fns"][main]["body"]);
    validates(&control);
}

/// `consume(b: Box<u64>) { Drop b; return }`, which validates.
fn with_consume(p: &mut Value) -> usize {
    let body = vec![stmt(p, json!({ "Drop": { "place": place(0, json!([])) } })), ret_unit(p)];
    let l = local(p, 0, box_u64(), false);
    add_fn(p, "consume", &[(0, "Value")], vec![l], json!("Unit"), &[], body)
}

/// S2-11, Core part (ch. 03 §6.2 `Drop`, §6.3 `E0923`): `Drop` of a place already moved
/// into a call. An unsound validator would accept a double free.
#[test]
#[ignore = "enabled by lane L5: drop and linearity checks (E0923; also L0 Drop, Box)"]
fn s2_11_core_drop_of_moved_place() {
    let mut p = base();
    let consume = with_consume(&mut p);
    validates(&p);
    let body = vec![
        stmt(&p, json!({ "Call": { "args": [{ "Value": { "Move": 0 } }], "callee": { "Fn": consume }, "dst": null, "ghost_args": [] } })),
        stmt(&p, json!({ "Drop": { "place": place(0, json!([])) } })),
        ret_unit(&p),
    ];
    let l = local(&p, 0, box_u64(), false);
    add_fn(&mut p, "dropped_after_move", &[(0, "Value")], vec![l], json!("Unit"), &[], body);
    refused_with(&p, "E0923");
}

/// Proposed S2-43a (beyond 09 §4; plan §6 risk "double drop"): two `Drop`s of one place.
#[test]
#[ignore = "enabled by lane L5: drop and linearity checks (proposed S2-43a, E0923; also L0)"]
fn s2_43a_core_double_drop() {
    let mut p = base();
    let body = vec![
        stmt(&p, json!({ "Drop": { "place": place(0, json!([])) } })),
        stmt(&p, json!({ "Drop": { "place": place(0, json!([])) } })),
        ret_unit(&p),
    ];
    let l = local(&p, 0, box_u64(), false);
    add_fn(&mut p, "dropped_twice", &[(0, "Value")], vec![l], json!("Unit"), &[], body);
    refused_with(&p, "E0923");
}

/// Proposed S2-43b (beyond 09 §4; ch. 03 §6.3 "every affine local uninitialised at
/// `Return`"): an affine parameter still initialised at `Return`, i.e. a leak that no proof
/// would notice (S2-20 is the native form).
#[test]
#[ignore = "enabled by lane L5: drop and linearity checks (proposed S2-43b, E0923; also L0)"]
fn s2_43b_core_affine_local_live_at_return() {
    let mut p = base();
    let body = vec![ret_unit(&p)];
    let l = local(&p, 0, box_u64(), false);
    add_fn(&mut p, "leaks", &[(0, "Value")], vec![l], json!("Unit"), &[], body);
    refused_with(&p, "E0923");
    // The control: `consume` drops it.
    let mut control = base();
    with_consume(&mut control);
    validates(&control);
}

/// A function `spawner(n: u64)` that spawns `callee(n)`.
fn with_spawner(p: &mut Value, callee: usize) {
    let body = vec![stmt(p, json!({ "Spawn": { "args": [{ "Copy": 0 }], "callee": callee, "dst": 1 } })), ret_unit(p)];
    let locals = vec![local(p, 0, u64_ty(), false), local(p, 1, json!({ "Option": { "Task": { "Int": "U64" } } }), false)];
    add_fn(p, "spawner", &[(0, "Value")], locals, json!("Unit"), &["Alloc", "Thread"], body);
}

/// S2-14, Core part (ch. 03 §6.2 `Spawn`, §6.3 `E0924`): a `Spawn` whose callee takes a
/// reference parameter. A task may outlive the spawner's frame, so an unsound validator
/// would let it read a dead local (D-187). The control spawns a by-value callee.
#[test]
#[ignore = "enabled by lane L5: Spawn and WithLock shapes (E0924; also L0 Spawn, Task)"]
fn s2_14_core_spawn_with_loan_parameter() {
    let mut p = base();
    let peek = fn_index(&p, "peek");
    with_spawner(&mut p, peek);
    refused_with(&p, "E0924");
    let mut control = base();
    let h = fn_index(&control, "h");
    with_spawner(&mut control, h);
    free_of(&control, "E0924");
}

/// S2-21, Core part (ch. 03 §6.2 `Deref`, §6.3 `E0927`): an exclusive loan through `Deref`
/// of a `Shared<u64>`. The payload is shared by every clone, so an unsound validator would
/// admit a data race and invalidate every other clone's facts. The control lends it shared.
#[test]
#[ignore = "enabled by lane L5: writes through Shared (E0927; also L0 Deref, Shared)"]
fn s2_21_core_write_through_shared() {
    let build = |callee: &str, arg: &str| {
        let mut p = base();
        let f = fn_index(&p, callee);
        let dst = if callee == "peek" { json!(1) } else { json!(null) };
        let mut loan = serde_json::Map::new();
        loan.insert(arg.to_string(), place(0, json!(["Deref"])));
        let loan = Value::Object(loan);
        let body = vec![
            stmt(&p, json!({ "Call": { "args": [loan.clone()], "callee": { "Fn": f }, "dst": dst, "ghost_args": [] } })),
            stmt(&p, json!({ "Drop": { "place": place(0, json!([])) } })),
            ret_unit(&p),
        ];
        let locals = vec![local(&p, 0, json!({ "Shared": { "Int": "U64" } }), false), local(&p, 1, u64_ty(), false)];
        add_fn(&mut p, "poke", &[(0, "Value")], locals, json!("Unit"), &[], body);
        p
    };
    refused_with(&build("set", "Mut"), "E0927");
    free_of(&build("peek", "Shared"), "E0927");
}

/// Proposed S2-44 (beyond 09 §4; ch. 03 §6.3 `E0926`; plan §6 risk "a total function
/// reaching a partial one"): the total `g` calls `h`, marked `partial`. The front end
/// refuses the source with `E0738` (S2-15); an unsound validator would let a total
/// function's termination proof rest on a function that has none.
#[test]
#[ignore = "enabled by lane L5: partial call rule (proposed S2-44, E0926; also L0 Func::partial)"]
fn s2_44_core_total_calls_partial() {
    let original = base();
    free_of(&original, "E0926");
    let mut p = original.clone();
    let h = fn_index(&p, "h");
    p["fns"][h]["partial"] = json!(true);
    refused_with(&p, "E0926");
}

// ---- inventory --------------------------------------------------------------------------------

#[test]
fn ignored_tests_name_their_lane() {
    let lanes = services_common::assert_lane_reasons(include_str!("services_core.rs"));
    assert!(lanes.contains("L5"), "{lanes:?}");
}
