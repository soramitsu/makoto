use super::*;

const GOLDEN: &[u8] = include_bytes!("../../tests/wire/true-intro.json");

// Test the exact published threshold without another threshold masking it.
const LIFTED: Limits = Limits {
    bytes: usize::MAX,
    names: usize::MAX,
    component: usize::MAX,
    levels: usize::MAX,
    exprs: usize::MAX,
    decls: usize::MAX,
    universes: usize::MAX,
    binders: usize::MAX,
    height: usize::MAX,
    digits: usize::MAX,
    string: usize::MAX,
};

fn golden() -> Evidence {
    Evidence::decode(GOLDEN).unwrap()
}

fn value() -> Value {
    makoto_base::from_canonical(std::str::from_utf8(GOLDEN).unwrap()).unwrap()
}

fn wire(v: &Value) -> Vec<u8> {
    to_canonical(v).unwrap().into_bytes()
}

fn rejected(v: &Value, code: &str) {
    let err = Evidence::decode(&wire(v)).unwrap_err();
    assert_eq!(err.code, code, "{}", err.message);
}

fn push(ev: &mut Evidence, e: Expr) -> u32 {
    let i = ev.exprs.len() as u32;
    ev.exprs.push(e);
    i
}

fn round_trip(ev: &Evidence) {
    let bytes = ev.encode().unwrap();
    assert_eq!(Evidence::decode(&bytes).unwrap(), *ev);
    let json = makoto_base::from_canonical(std::str::from_utf8(&bytes).unwrap()).unwrap();
    assert_eq!(wire(&json), bytes);
}

#[test]
fn golden_true_intro_round_trips_and_binds_all_envelope_fields() {
    let e = golden();
    assert_eq!(e.encode().unwrap(), GOLDEN);
    assert_eq!(
        e.digest().unwrap().to_hex(),
        "b1334559fb3d1de1b48194d9458a1f2a9e1a41f60b09b0f55c16e6f69660ac1c"
    );
    assert_eq!(e.exprs, [Expr::Const(2, vec![])]);
    e.bind(e.base, &e.goal.id, e.goal.digest).unwrap();
    assert_eq!(
        e.bind(Digest([2; 32]), &e.goal.id, e.goal.digest)
            .unwrap_err()
            .code,
        ENVELOPE
    );
    assert_eq!(
        e.bind(e.base, "main::main#s1.assert.1", e.goal.digest)
            .unwrap_err()
            .code,
        ENVELOPE
    );
    assert_eq!(
        e.bind(e.base, &e.goal.id, Digest([2; 32]))
            .unwrap_err()
            .code,
        ENVELOPE
    );
    let mut bad = value();
    bad["exprs"][0] = json!(["b", 0]);
    assert_eq!(
        Evidence::decode_bound(&wire(&bad), Digest([2; 32]), &e.goal.id, e.goal.digest)
            .unwrap_err()
            .code,
        ENVELOPE
    );
    for (field, invalid) in [
        ("evidence", json!(2)),
        ("profile", json!("saniwa/0.2")),
        ("base", json!("sha256:AAA")),
        ("proof", json!(-1)),
    ] {
        let mut v = value();
        v[field] = invalid;
        rejected(&v, FORMAT);
    }
}

#[test]
fn malformed_and_noncanonical_octets() {
    let base = std::str::from_utf8(GOLDEN).unwrap();
    for text in [
        format!("{base}\n"),
        format!("{base}{{}}"),
        format!(" {base}"),
        base.replace(r#"["c",2,[]]"#, r#"["j",0,9223372036854775808,0]"#),
        format!("\u{feff}{base}"),
        base.replace("\"proof\":0", "\"proof\":0,\"proof\":0"),
        base.replace("\"proof\":0", "\"proof\":00"),
        base.replace("\"proof\":0", "\"proof\":0.0"),
        base.replace("\"proof\":0", "\"proof\":-0"),
        base.replace("\"base\":", "\"base\" :"),
        base.replace("True", r"Tr\u0075e"),
        base.replace("True", r"\u000a"),
        base.replace("True", r"\u001A"),
        base.replace("True", r"\/"),
        base.replace("True", r"\ud800"),
        base.replace("True", "\0"),
        base.replace("\"decls\":[]", "\"decls\":{}"),
    ] {
        assert!(Evidence::decode(text.as_bytes()).is_err(), "{text:?}");
    }
    let mut invalid_utf8 = GOLDEN.to_vec();
    invalid_utf8[0] = 0xff;
    assert_eq!(Evidence::decode(&invalid_utf8).unwrap_err().code, FORMAT);
    let mut e = golden();
    e.names[1] = Name::Str(
        0,
        (0..=31).map(char::from).collect::<String>() + "\"\\élève/😼",
    );
    round_trip(&e);
}

#[test]
fn rejects_extensions_to_the_object_language() {
    for (field, entry) in [
        ("decls", json!({"k":"axiom","lp":[],"ty":0,"val":0})),
        ("decls", json!({"k":"opaque","lp":[],"ty":0,"val":0})),
        (
            "decls",
            json!({"k":"def","lp":[],"ty":0,"val":0,"hint":["a"],"safety":"unsafe"}),
        ),
        ("decls", json!({"k":"partial","lp":[],"ty":0,"val":0})),
        (
            "decls",
            json!({"k":"thm","lp":[],"ty":0,"val":0,"name":"True.intro"}),
        ),
        ("decls", json!({"k":"def","lp":[],"ty":0,"val":0})),
        (
            "decls",
            json!({"k":"def","lp":[],"ty":0,"val":0,"hint":["r",4294967296u64]}),
        ),
        ("exprs", json!(["f", 0])),
        ("exprs", json!(["m", 0])),
        ("exprs", json!(["metadata", 0])),
        ("exprs", json!(["n", "01"])),
        ("exprs", json!(["n", ""])),
        ("exprs", json!(["n", "１２"])),
        ("exprs", json!(["c", 1, [], 0])),
        ("exprs", json!(["a", 0])),
        ("levels", json!(["v", 0])),
        ("names", json!(["n", 0, 4294967296u64])),
    ] {
        let mut v = value();
        v[field].as_array_mut().unwrap().push(entry);
        rejected(&v, FORMAT);
    }
    let mut v = value();
    v["goal"]["statement"] = json!("True");
    rejected(&v, FORMAT);
    let mut v = value();
    v["autorun"] = json!("macro");
    rejected(&v, FORMAT);
}

#[test]
fn forward_edges_unused_payload_and_malformed_roots() {
    for (key, rows) in [
        ("exprs", json!([["a", 0, 0]])),
        ("exprs", json!([["a", 1, 1], ["c", 2, []]])),
        ("names", json!([["a"], ["s", 2, "True"], ["s", 0, "intro"]])),
        ("names", json!([["a"], ["a"], ["s", 0, "intro"]])),
        ("levels", json!([["s", 0]])),
        ("levels", json!([["z"]])),
        ("exprs", json!([["c", 2, []], ["n", "0"]])),
        ("exprs", json!([["b", 0]])),
        ("exprs", json!([["u", 1]])),
        ("exprs", json!([["c", 8, []]])),
        ("exprs", json!([["x", 0, []]])),
        ("decls", json!([{"k":"thm","lp":[],"ty":0,"val":0}])),
    ] {
        let mut v = value();
        v[key] = rows;
        rejected(&v, STRUCTURE);
    }

    let mut v = value();
    v["exprs"] = json!([["c", 2, []], ["x", 0, []], ["x", 1, []]]);
    v["proof"] = json!(1);
    for back in [1, 2] {
        v["decls"] =
            json!([{"k":"thm","lp":[],"ty":0,"val":back},{"k":"thm","lp":[],"ty":0,"val":0}]);
        rejected(&v, STRUCTURE);
    }
    let mut v = value();
    v["proof"] = json!(1);
    rejected(&v, STRUCTURE);
    let mut v = value();
    v["names"]
        .as_array_mut()
        .unwrap()
        .push(json!(["s", 0, "unused"]));
    rejected(&v, STRUCTURE);
}

#[test]
fn binder_demand_on_shared_nodes_and_separate_roots() {
    let mut e = golden();
    let bvar = push(&mut e, Expr::BVar(0));
    e.proof = push(&mut e, Expr::Lambda(0, 0, bvar));
    round_trip(&e);
    // The shared occurrence under a binder cannot close its unbound sibling.
    let lambda = e.proof;
    e.proof = push(&mut e, Expr::App(lambda, bvar));
    assert_eq!(e.encode().unwrap_err().code, STRUCTURE);
    // Let values and binder types do not enter the binder.
    for bad in [Expr::Let(0, 0, bvar, bvar), Expr::Forall(0, bvar, 0)] {
        e.exprs[3] = bad;
        assert_eq!(e.encode().unwrap_err().code, STRUCTURE);
    }
    // Even a reference under a binder starts the auxiliary at depth zero.
    let mut v = value();
    v["exprs"] = json!([["c", 2, []], ["b", 0], ["x", 0, []], ["l", 0, 0, 2]]);
    v["proof"] = json!(3);
    for (ty, val) in [(1, 0), (0, 1)] {
        v["decls"] = json!([{"k":"thm","lp":[],"ty":ty,"val":val}]);
        rejected(&v, STRUCTURE);
    }
}

#[test]
fn structural_universe_names_and_per_root_scope() {
    let mut v = value();
    // Distinct table entries for the same structural universe name.
    v["names"] = json!([["a"], ["s", 0, "u"], ["s", 0, "u"]]);
    v["levels"] = json!([["p", 2], ["s", 0], ["i", 0, 1], ["m", 2, 0]]);
    v["exprs"] = json!([["u", 3], ["x", 0, []]]);
    v["decls"] = json!([{"k":"thm","lp":[1],"ty":0,"val":0}]);
    v["proof"] = json!(1);
    let bytes = wire(&v);
    assert_eq!(Evidence::decode(&bytes).unwrap().encode().unwrap(), bytes);
    v["decls"][0]["lp"] = json!([1, 2]);
    rejected(&v, STRUCTURE);
    v["decls"][0]["lp"] = json!([]);
    rejected(&v, STRUCTURE);
    v["decls"][0]["lp"] = json!([1]);
    v["exprs"][1] = json!(["x", 0, [3]]);
    rejected(&v, STRUCTURE);
    v["exprs"][1] = json!(["x", 0, []]);
    v["exprs"].as_array_mut().unwrap().push(json!(["x", 1, []]));
    v["decls"]
        .as_array_mut()
        .unwrap()
        .push(json!({"k":"thm","lp":[],"ty":0,"val":1}));
    v["proof"] = json!(2);
    rejected(&v, STRUCTURE);
}

#[test]
fn all_definition_hints_and_literal_and_projection_payloads_round_trip() {
    let mut e = golden();
    e.names.push(Name::Num(2, u32::MAX));
    e.levels.push(Level::Zero);
    let str_lit = push(&mut e, Expr::Str("証\n".into()));
    let nat_lit = push(&mut e, Expr::Nat("0".into()));
    let proj = push(&mut e, Expr::Proj(3, i64::MAX as u64, str_lit));
    let body = push(&mut e, Expr::Let(0, 0, nat_lit, proj));
    let ty = push(&mut e, Expr::Forall(1, 0, 0));
    e.decls.push(Decl {
        lp: vec![],
        ty,
        val: body,
        hint: Some(Hint::Opaque),
    });
    for hint in [Hint::Abbrev, Hint::Regular(u32::MAX)] {
        let d = (e.decls.len() - 1) as u32;
        let prev = push(&mut e, Expr::Aux(d, vec![]));
        e.decls.push(Decl {
            lp: vec![],
            ty,
            val: prev,
            hint: Some(hint),
        });
    }
    e.proof = push(&mut e, Expr::Aux(2, vec![0]));
    round_trip(&e);
}

// The independent vectors below construct boundaries of the wire format. They are
// structural vectors; the Lean tests exercise typing and work exhaustion.
#[test]
fn production_text_limits_bound_decoded_bytes() {
    for (slot, limit, ch) in [
        ("name", LIMITS.component, 'é'),
        ("str", LIMITS.string, '\0'),
        ("nat", LIMITS.digits, '7'),
    ] {
        let mut v = value();
        let text = ch.to_string().repeat(limit / ch.len_utf8());
        let change = |v: &mut Value, s: String| match slot {
            "name" => v["names"][1][2] = json!(s),
            "str" | "nat" => {
                v["exprs"] = json!([
                    ["c", 2, []],
                    [if slot == "str" { "t" } else { "n" }, s],
                    ["a", 0, 1]
                ]);
                v["proof"] = json!(2);
            }
            _ => unreachable!(),
        };
        let independent = match slot {
            "name" => Limits {
                component: limit,
                ..LIFTED
            },
            "str" => Limits {
                string: limit,
                ..LIFTED
            },
            _ => Limits {
                digits: limit,
                ..LIFTED
            },
        };
        change(&mut v, text.clone());
        parse::decode(&wire(&v), independent).unwrap();
        change(&mut v, text + "0");
        assert_eq!(
            parse::decode(&wire(&v), independent).unwrap_err().code,
            LIMIT
        );
    }
}

#[test]
fn production_universe_arity_boundaries() {
    let independent = Limits {
        universes: LIMITS.universes,
        ..LIFTED
    };
    let mut v = value();
    v["levels"] = json!([["z"]]);
    v["exprs"][0][2] = json!(vec![0; LIMITS.universes]);
    parse::decode(&wire(&v), independent).unwrap();
    v["exprs"][0][2].as_array_mut().unwrap().push(json!(0));
    assert_eq!(
        parse::decode(&wire(&v), independent).unwrap_err().code,
        LIMIT
    );
    let mut v = value();
    let names = v["names"].as_array_mut().unwrap();
    for n in 0..LIMITS.universes {
        names.push(json!(["n", 0, n]));
    }
    v["decls"] =
        json!([{"k":"thm","ty":0,"val":0,"lp":(3..LIMITS.universes + 3).collect::<Vec<_>>()}]);
    v["exprs"].as_array_mut().unwrap().push(json!(["x", 0, []]));
    v["proof"] = json!(1);
    parse::decode(&wire(&v), independent).unwrap();
    v["decls"][0]["lp"].as_array_mut().unwrap().push(json!(0));
    assert_eq!(
        parse::decode(&wire(&v), independent).unwrap_err().code,
        LIMIT
    );
}

#[test]
fn production_binder_and_dag_height_boundaries() {
    for (binders, count) in [(true, LIMITS.binders), (false, LIMITS.height - 1)] {
        let independent = if binders {
            Limits {
                binders: LIMITS.binders,
                ..LIFTED
            }
        } else {
            Limits {
                height: LIMITS.height,
                ..LIFTED
            }
        };
        let mut v = value();
        for i in 0..count {
            let row = if binders {
                json!(["l", 0, 0, i])
            } else {
                json!(["a", i, i])
            };
            v["exprs"].as_array_mut().unwrap().push(row);
        }
        v["proof"] = json!(count);
        parse::decode(&wire(&v), independent).unwrap();
        let extra = if binders {
            json!(["l", 0, 0, count])
        } else {
            json!(["a", count, count])
        };
        v["exprs"].as_array_mut().unwrap().push(extra);
        assert_eq!(
            parse::decode(&wire(&v), independent).unwrap_err().code,
            LIMIT
        );
    }
}

#[test]
fn byte_budget_stops_before_json_parsing() {
    let limits = Limits {
        bytes: GOLDEN.len(),
        ..LIMITS
    };
    parse::decode(GOLDEN, limits).unwrap();
    let mut bytes = GOLDEN.to_vec();
    bytes.push(0xff);
    assert_eq!(parse::decode(&bytes, limits).unwrap_err().code, LIMIT);
}

/// Assemble the largest tables directly as canonical bytes. A serde_json::Value
/// representation of the two-million-entry vector would dwarf its on-wire size.
#[test]
fn full_size_table_and_object_vectors() {
    use std::fmt::Write as _;
    let base = std::str::from_utf8(GOLDEN).unwrap();
    let base_expr = r#"[["c",2,[]]]"#;
    let base_names = r#"[["a"],["s",0,"True"],["s",1,"intro"]]"#;

    fn at_and_over(mut bytes: String, field: &str, row: &str) {
        let independent = match field {
            "names" => Limits {
                names: LIMITS.names,
                ..LIFTED
            },
            "levels" => Limits {
                levels: LIMITS.levels,
                ..LIFTED
            },
            "decls" => Limits {
                decls: LIMITS.decls,
                ..LIFTED
            },
            "exprs" => Limits {
                exprs: LIMITS.exprs,
                ..LIFTED
            },
            _ => unreachable!(),
        };
        parse::decode(bytes.as_bytes(), independent).unwrap();
        // Append a row to the chosen table. Top-level keys follow immediately
        // after each table's closing bracket in the canonical envelope.
        let start = bytes.find(&format!("\"{field}\":[")).unwrap();
        let next = match field {
            "names" => "profile",
            "levels" => "names",
            "decls" => "evidence",
            "exprs" => "goal",
            _ => unreachable!(),
        };
        let end = bytes[start..].find(&format!("],\"{next}\":")).unwrap() + start;
        bytes.insert_str(end, &format!(",{row}"));
        assert_eq!(
            parse::decode(bytes.as_bytes(), independent)
                .unwrap_err()
                .code,
            LIMIT
        );
    }

    let mut names = String::from(r#"[["a"]"#);
    for i in 1..LIMITS.names {
        write!(names, r#",["n",{},0]"#, i - 1).unwrap();
    }
    names.push(']');
    let bytes = base
        .replace(base_names, &names)
        .replace(base_expr, &format!(r#"[["c",{},[]]]"#, LIMITS.names - 1));
    drop(names);
    at_and_over(bytes, "names", r#"["s",0,"extra"]"#);

    let mut levels = String::from(r#"[["z"]"#);
    for i in 1..LIMITS.levels {
        write!(levels, r#",["s",{}]"#, i - 1).unwrap();
    }
    levels.push(']');
    let bytes = base
        .replace(r#""levels":[]"#, &format!(r#""levels":{levels}"#))
        .replace(base_expr, &format!(r#"[["c",2,[{}]]]"#, LIMITS.levels - 1));
    drop(levels);
    at_and_over(bytes, "levels", r#"["z"]"#);

    let mut decls = String::from("[");
    let mut exprs = String::from(r#"[["c",2,[]]"#);
    for i in 0..LIMITS.decls {
        if i != 0 {
            decls.push(',');
        }
        write!(decls, r#"{{"k":"thm","lp":[],"ty":0,"val":{i}}}"#).unwrap();
        write!(exprs, r#",["x",{i},[]]"#).unwrap();
    }
    decls.push(']');
    exprs.push(']');
    let bytes = base
        .replace(base_expr, &exprs)
        .replace(r#""decls":[]"#, &format!(r#""decls":{decls}"#))
        .replace(r#""proof":0"#, &format!(r#""proof":{}"#, LIMITS.decls));
    drop(decls);
    drop(exprs);
    at_and_over(bytes, "decls", r#"{"k":"thm","lp":[],"ty":0,"val":0}"#);

    // Full balanced binary tree, followed by a projection, has exactly 2^21
    // entries, all reachable, while staying below the depth and height limits.
    let leaves = LIMITS.exprs / 2;
    let mut exprs = String::from("[");
    for i in 0..leaves {
        if i != 0 {
            exprs.push(',');
        }
        exprs.push_str(r#"["c",2,[]]"#);
    }
    for pair in 0..leaves - 1 {
        write!(exprs, r#",["a",{},{}]"#, 2 * pair, 2 * pair + 1).unwrap();
    }
    write!(exprs, r#",["j",1,0,{}]]"#, LIMITS.exprs - 2).unwrap();
    let bytes = base
        .replace(base_expr, &exprs)
        .replace(r#""proof":0"#, &format!(r#""proof":{}"#, LIMITS.exprs - 1));
    drop(exprs);
    at_and_over(bytes, "exprs", r#"["c",2,[]]"#);

    let pos = base.find("main::").unwrap();
    let mut bytes = Vec::with_capacity(MAX_EVIDENCE_BYTES + 1);
    bytes.extend_from_slice(&base.as_bytes()[..pos]);
    bytes.resize(bytes.len() + MAX_EVIDENCE_BYTES - base.len(), b'a');
    bytes.extend_from_slice(&base.as_bytes()[pos..]);
    assert_eq!(bytes.len(), MAX_EVIDENCE_BYTES);
    let independent = Limits {
        bytes: LIMITS.bytes,
        ..LIFTED
    };
    parse::decode(&bytes, independent).unwrap();
    bytes.push(b' ');
    assert_eq!(parse::decode(&bytes, independent).unwrap_err().code, LIMIT);
}

#[test]
fn production_profile_enforces_combined_limits() {
    let mut e = golden();
    e.names[1] = Name::Str(0, "ø".repeat(LIMITS.component / 2));
    e.levels.push(Level::Zero);
    e.exprs[0] = Expr::Const(2, vec![0; LIMITS.universes]);
    let n = push(&mut e, Expr::Nat("1".repeat(LIMITS.digits)));
    let t = push(&mut e, Expr::Str("\n".repeat(LIMITS.string)));
    let mut body = push(&mut e, Expr::Let(0, 0, n, t));
    for _ in 1..LIMITS.binders {
        body = push(&mut e, Expr::Lambda(0, 0, body));
    }
    e.proof = body;
    let bytes = e.encode().unwrap();
    assert_eq!(Evidence::decode(&bytes).unwrap(), e);
    e.proof = push(&mut e, Expr::Forall(0, 0, body));
    assert_eq!(e.encode().unwrap_err().code, LIMIT);
}
