use super::super::shape::Shape;
use super::*;
use makoto_front::{check_linked_package_as, LanguageProfile, Options};

fn pair(src: &str) -> (Program, FnId, FnId) {
    let src = format!("{src}\nfn main() {{}}");
    let p = check_linked_package_as(
        LanguageProfile::V0_2,
        &[("src/main.mkt", src.as_bytes())],
        &Options::default(),
        &[],
    )
    .unwrap()
    .program;
    let id = |name| FnId(p.fns.iter().position(|f| f.name.name == name).unwrap() as u32);
    let (a, b) = (id("exact"), id("preview"));
    (p, a, b)
}

fn compare(src: &str) -> Result<Json, String> {
    let (p, a, b) = pair(src);
    prove(&p, a, b, &json!("all"))
}

#[test]
fn refinement_uses_the_initial_input_and_preserves_all_final_writes() {
    use makoto_core::refinement::{prove, Mode};
    let src = r#"
        fn exact(x: &mut u8) -> u8 { x = 0; 0 }
        fn preview(y: &mut u8) -> u8 { let saved = y; y = 0; saved }
        fn prefer(x: u8, a: u8, b: u8) -> bool { b == x || a == b }
        fn invalid(x: &mut u8, a: u8, b: u8) -> bool { x = b; true }
    "#;
    let id =
        |p: &Program, name| FnId(p.fns.iter().position(|f| f.name.name == name).unwrap() as u32);
    let (p, a, b) = pair(src);
    let strict = Mode::Strict(id(&p, "prefer"));
    let proof = prove(&p, a, b, strict).unwrap();
    assert_eq!(proof["strict_witness"]["set_bits"], json!([[0, 0]]));
    assert!(prove(&p, b, a, strict).is_err());
    assert!(prove(&p, a, b, Mode::Behavioral(id(&p, "invalid"))).is_err());
    let (p, a, b) = pair(&src.replace("y = 0", "y = 1"));
    assert!(prove(&p, a, b, Mode::Strict(id(&p, "prefer"))).is_err());
}

#[test]
fn strict_gain_can_cover_both_branches_of_an_arbitrary_helper_result() {
    use makoto_core::refinement::{prove, Mode};
    let (p, a, b) = pair(
        r#"
        fn opaque(x: u8) -> bool { x == 0 }
        fn exact(x: u8) -> u8 { if opaque(x) { return 0; } 1 }
        fn preview(x: u8) -> u8 { if opaque(x) { return 1; } 2 }
        fn higher(a: u8, b: u8) -> bool { b >= a }
    "#,
    );
    let id = FnId(p.fns.iter().position(|f| f.name.name == "higher").unwrap() as u32);
    let proof = prove(&p, a, b, Mode::Strict(id)).unwrap();
    assert_eq!(proof["strict_witness"]["set_bits"], json!([]));
    assert_eq!(proof["matched_calls"], 1);
    assert_eq!(proof["return_paths"], 2);
}

#[test]
fn vector_identity_replays_with_the_original_model_length() {
    let (p, a, b) = pair(
        "fn exact(x:Vec<u8>) -> Vec<u8> { x }
         fn preview(y:Vec<u8>) -> Vec<u8> { y }",
    );
    let proof = prove(&p, a, b, &json!("all")).unwrap();
    assert_eq!(proof["method"], "core-identity-v1");
    assert_eq!(
        proof["canonical_bytes"],
        makoto_core::vector_model_bytes(&p, a).unwrap().len()
    );
    assert_eq!(
        proof["teacher_digest"],
        makoto_core::vector_model_digest(&p, a).unwrap()
    );
}

#[test]
fn projections_check_complete_helper_inputs_and_active_option_payloads() {
    let src = r#"
        fn update(s: &mut u8) { s = 1; }
        fn exact(a: &mut u8, x: u8, b: &mut Option<u8>) -> u8 {
            a = 0; update(&mut a); b = Some(x); x
        }
        fn preview(s: &mut u8, y: u8, t: &mut Option<u8>) -> u8 {
            s = 0; update(&mut s); t = Some(y); y
        }
    "#;
    let (p, a, b) = pair(src);
    let paths = ["2".to_owned()];
    let observed = Mode::Observational(&paths);
    let proof = core_proof::prove(&p, a, b, observed).unwrap();
    assert_eq!(proof["matched_calls"], 1);
    for bad in [
        vec![],
        vec!["1"],
        vec!["2", "2"],
        vec!["02"],
        vec!["2.0"],
        vec!["2."],
    ] {
        let paths = bad.into_iter().map(String::from).collect::<Vec<_>>();
        assert!(core_proof::prove(&p, a, b, Mode::Observational(&paths)).is_err());
    }
    let (p, a, b) = pair(&src.replace("Some(y)", "Some(0)"));
    assert!(core_proof::prove(&p, a, b, Mode::ReturnValue).is_ok());
    assert!(core_proof::prove(&p, a, b, observed).is_err());
    let (p, a, b) = pair(&src.replace("s = 0;", "s = 1;"));
    for mode in [Mode::ReturnValue, observed, Mode::FullState] {
        assert!(core_proof::prove(&p, a, b, mode).is_err());
    }
}

#[test]
fn explicit_loop_proof_requires_a_loop_but_allows_matching_steps() {
    let (p, a, b) = pair("fn exact(x:u8)->u8 {x} fn preview(y:u8)->u8 {y}");
    assert!(core_proof::prove(&p, a, b, Mode::Loop).is_err());
    assert!(core_proof::prove(&p, a, b, Mode::ReturnValue).is_ok());
    let step = "let mut i = 0u8; while i < x invariant i <= x decreases x - i { i += 1; } i";
    let (p, a, b) = pair(&format!(
        "fn exact(x:u8)->u8 {{{step}}} fn preview(x:u8)->u8 {{{step}}}"
    ));
    let proof = core_proof::prove(&p, a, b, Mode::Loop).unwrap();
    assert_eq!(proof["method"], "core-loop-v1");
    assert_eq!(proof["candidate_unrolls"], 0);
}

fn scalar(ty: &str, result: &str, left: &str, right: &str) -> Result<Json, String> {
    compare(&format!(
        "fn exact(x:{ty}, y:{ty}) -> {result} {{ {left} }}
         fn preview(x:{ty}, y:{ty}) -> {result} {{ {right} }}"
    ))
}

#[test]
fn state_checks_mutations_and_enum_payloads_through_terminal_guards() {
    let source = r#"
        #[derive(Copy)]
        struct State { ready: bool, data: [u8; 2] }
        #[derive(Copy)]
        enum Event { Idle, Wrote([u8; 2]) }
        fn update(s: &mut State) -> bool { s.data[0] = 7; s.ready }
        fn other(s: &mut State) -> bool { s.data[1] = 7; s.ready }
        fn exact(s: &mut State) -> Event {
            let ok = update(&mut s);
            if ok { s.ready = false; return Event::Wrote(s.data); }
            Event::Idle
        }
        fn preview(s: &mut State) -> Event {
            let flag = update(&mut s);
            if !flag { return Event::Idle; }
            s.ready = false;
            return Event::Wrote(s.data);
        }
    "#;
    let proof = compare(source).unwrap();
    assert_eq!(proof["method"], "core-state-v1");
    assert_eq!(proof["mutable_parameters"], json!([0]));
    assert_eq!(proof["candidate_inverted_guards"], 1);
    assert_eq!(proof["functions"], 2);
    assert_eq!(proof, compare(source).unwrap());
    for change in [
        source.replace("flag = update", "flag = other"),
        source.replace("s.ready = false;\n", "s.ready = true;\n"),
        source.replace("if !flag", "if flag"),
        source.replace("return Event::Idle;", "s.ready = true; return Event::Idle;"),
        source.replace(
            "return Event::Wrote(s.data);\n",
            "return Event::Wrote([0; 2]);\n",
        ),
    ] {
        assert!(compare(&change).unwrap_err().contains("transitions differ"));
    }
}

#[test]
fn state_preserves_parameter_order_and_refuses_conditional_scope() {
    let src = "fn exact(a:&mut u8,b:&mut u8) -> bool { a=1; true }
               fn preview(x:&mut u8,y:&mut u8) -> bool { x=1; true }
               fn main() {}";
    let p = check_linked_package_as(
        LanguageProfile::V0_2,
        &[("src/main.mkt", src.as_bytes())],
        &Options::default(),
        &[],
    )
    .unwrap()
    .program;
    let id = |name| FnId(p.fns.iter().position(|f| f.name.name == name).unwrap() as u32);
    let (a, b) = (id("exact"), id("preview"));
    let proof = prove(&p, a, b, &json!("all")).unwrap();
    assert_eq!(proof["mutable_parameters"], json!([0, 1]));
    assert!(prove(&p, a, b, &json!("all-success")).is_err());
    assert!(Shape::check_signature(&p, a, b).is_err());
    let changed = src.split("fn main").next().unwrap().replace("x=1", "y=1");
    assert!(compare(&changed)
        .unwrap_err()
        .contains("transitions differ"));
}

#[test]
fn state_semantic_checks_cache_payload_and_untouched_nested_fields() {
    let src = r#"
        #[derive(Copy)]
        struct Data { bytes: [u8; 4096], tag: u32 }
        #[derive(Copy)]
        struct State { active: bool, n: u64, cache: Option<[u32; 8]>, data: Data }
        #[derive(Copy)]
        enum Event { Idle, Found(u64, [u32; 8], u32) }
        fn fresh(s: &State) -> [u32; 8] { [s.data.tag; 8] }
        fn accept(s: &State, x: u32) -> bool { s.data.tag == x }
        fn advance(s: &mut State) -> bool { s.n = 0; s.active }
        fn exact(s: &mut State) -> Event {
            if !s.active { return Event::Idle; }
            if s.n >= 4294967296 {
                let advanced = advance(&mut s);
                if advanced { return Event::Found(0, [0; 8], s.data.tag); }
                return Event::Idle;
            }
            let words = match s.cache {
                Some(w) => w,
                None => { let a = fresh(&s); s.cache = Some(a); a },
            };
            let i = s.n;
            let ok = accept(&s, i as u32);
            s.n = i + 1;
            if ok { return Event::Found(i, words, s.data.tag ^ 9); }
            Event::Idle
        }
        fn preview(s: &mut State) -> Event {
            if !s.active { return Event::Idle; }
            if s.n > 4294967295 {
                let moved = advance(&mut s);
                if !moved { return Event::Idle; }
                return Event::Found(0, [0; 8], s.data.tag);
            }
            let saved = match s.cache {
                None => fresh(&s),
                Some(w) => w,
            };
            s.cache = Some(saved);
            let before = s.n;
            let hit = accept(&s, before as u32);
            s.n = 1 + before;
            if !hit { return Event::Idle; }
            Event::Found(before, saved, 9 ^ s.data.tag)
        }
    "#;
    let proof = compare(src).unwrap();
    assert_eq!(proof["method"], FULL_STATE_METHOD);
    assert_eq!(proof["return_paths"], 7);
    assert_eq!(proof["matched_calls"], 4);
    assert_eq!(proof["mutable_parameters"], json!([0]));
    assert_eq!(proof, compare(src).unwrap());
    for (from, to) in [
        ("s.cache = Some(saved);", ""),
        ("s.cache = Some(saved);", "s.cache = Some([0; 8]);"),
        ("before as u32", "0"),
        ("if !hit {", "if !hit { s.data.bytes[4095] = 0;"),
        ("if !moved {", "if !moved { s.n = 0;"),
        ("before, saved,", "s.n, saved,"),
        ("9 ^ s.data.tag", "8 ^ s.data.tag"),
        ("s.n > 4294967295", "s.n >= 4294967295"),
    ] {
        assert!(compare(&src.replace(from, to)).is_err(), "{to}");
    }
}

#[test]
fn state_semantic_checks_sibling_loans_snapshots_and_ordered_outputs() {
    let src = r#"
        #[derive(Copy)]
        struct Pair { x: u8, y: u8 }
        fn edit(a: &mut u8, b: &mut u8) { a = 1; b = 2; }
        fn exact(s: &mut Pair, flag: bool, second: &mut u8) -> u8 {
            let old_x = s.x;
            s.x = 0;
            s.y = 0;
            edit(&mut s.x, &mut s.y);
            if flag { second = s.y; }
            old_x
        }
        fn preview(t: &mut Pair, flag: bool, out: &mut u8) -> u8 {
            let previous = t;
            t.y = 0;
            t.x = 0;
            edit(&mut t.x, &mut t.y);
            if !flag { return previous.x; }
            out = t.y;
            previous.x
        }
    "#;
    let proof = compare(src).unwrap();
    assert_eq!(proof["method"], FULL_STATE_METHOD);
    assert_eq!(proof["mutable_parameters"], json!([0, 2]));
    for (from, to) in [
        ("&mut t.x, &mut t.y", "&mut t.y, &mut t.x"),
        ("t.x = 0;", "t.x = 1;"),
        ("out = t.y;", "out = t.x;"),
        ("return previous.x;", "return t.x;"),
    ] {
        assert!(compare(&src.replace(from, to)).is_err(), "{to}");
    }
}

#[test]
fn state_semantic_splits_both_sides_and_rejects_live_faults() {
    let src = r#"
        fn exact(s: &mut [u8; 2], n: u8) -> bool {
            s[1] = n;
            n != 255
        }
        fn preview(t: &mut [u8; 2], m: u8) -> bool {
            if m < 255 { t[1] = (m + 1) - 1; return true; }
            t[1] = 255;
            false
        }
    "#;
    let proof = compare(src).unwrap();
    assert_eq!(proof["return_paths"], 2);
    assert!(compare(&src.replace("t[1] = 255", "t[1] = (m + 1) - 1")).is_err());
    assert!(compare(&src.replace("t[1] = 255", "t[0] = 255")).is_err());
    assert!(compare(&src.replace("t[1] = 255", "t[1] = 254")).is_err());
}

fn proved(r: Result<Json, String>) {
    let info = r.unwrap();
    assert_eq!(info["method"], "core-scalar-v1");
    assert_eq!(info["domain"], "all");
    assert_ne!(info["teacher_digest"], info["candidate_digest"]);
    assert!(info["symbolic_regions"].as_u64().unwrap() > 0);
    assert!(info["decision_nodes"].as_u64().unwrap() > 0);
}

#[test]
fn compares_all_bits_including_sign_and_overflow() {
    for (ty, out, a, b) in [
        ("u8", "u8", "x + x", "x * 2"),
        ("u8", "u8", "x + 0", "x"),
        ("u8", "u8", "x ^ x", "0"),
        ("i16", "i16", "(x +% y) -% y", "x"),
        ("i8", "i8", "x + x", "x << 1"),
        ("i32", "i32", "x + y", "y + x"),
        ("i128", "bool", "x > y", "y < x"),
        ("u128", "bool", "x >= 256", "x > 255"),
        ("i64", "bool", "x < 0", "x <= -1"),
        ("u16", "bool", "x != 0", "x > 0"),
        ("u64", "u8", "x as% u8", "(x & 255) as u8"),
        ("u8", "u8", "(x +% y) -% y", "x | 0"),
        ("u8", "u8", "(x & y) | (x ^ y)", "x | y"),
        ("u8", "bool", "!(x <= y)", "x > y"),
    ] {
        proved(scalar(ty, out, a, b).map_err(|msg| format!("{ty}: {a} vs {b}: {msg}")));
    }
}

#[test]
fn refuses_changed_values_surviving_temporaries_and_hidden_faults() {
    for (ty, out, a, b) in [
        ("u8", "bool", "x > 5", "x >= 5"),
        ("i8", "bool", "x != 0", "x > 0"),
        ("u8", "u8", "x + y", "x +% y"),
        ("u8", "u8", "(x + 1) - 1", "x | 0"),
        ("i8", "i8", "x * 2", "x *% 2"),
        ("i8", "i8", "-x", "0 -% x"),
        ("i16", "u8", "x as u8", "x as% u8"),
        ("u8", "u8", "x << 1", "x <<% 1"),
        ("u8", "u8", "x / 2", "x >> 1"),
        (
            "u8",
            "u8",
            "let a=x +% y; let b=a ^ a; b | a",
            "let a=x -% y; let b=a ^ a; b | a",
        ),
        (
            "i8",
            "i8",
            "if x < 0 { x } else { y }",
            "if 0 > x { y } else { x }",
        ),
    ] {
        assert!(scalar(ty, out, a, b).is_err(), "{a} vs {b}");
    }
}

const SOURCE: &str = r#"
fn visit(x: u64) -> u64 decreases x {
    if x >= 256 { return visit(x - 1); }
    x
}
fn exact(x: u64) -> Vec<u8> uses alloc {
    let n = visit(x) as usize;
    let mut out: Vec<u8> = vec_new();
    let ready = vec_try_reserve(&mut out,n);
    if !ready { return vec_new(); }
    let mut i: usize = 0;
    while i < n invariant i <= n decreases n - i {
        vec_push(&mut out, i as u8);
        i = i + 1;
    }
    out
}
"#;

#[test]
fn matches_recursive_edges_and_checks_effects_at_each_loop_iteration() {
    let other = SOURCE
        .replace("exact", "preview")
        .replace("visit", "helper")
        .replace("x >= 256", "255 < x")
        .replace("i + 1", "1 + i");
    let check = |body: &str| compare(&format!("{SOURCE}\n{body}"));
    let proof = check(&other).unwrap();
    assert!(proof["symbolic_regions"].as_u64().unwrap() >= 2);
    proved(Ok(proof));
    for mutation in [
        other.replace("255 < x", "254 < x"),
        other.replace("x - 1", "x - 2"),
        other.replace("out,n", "out,1"),
        other.replace("1 + i", "2 + i"),
        other.replace("i as u8", "n as u8"),
        other.replace("vec_push(&mut out, i as u8);", ""),
    ] {
        assert_ne!(mutation, other);
        assert!(check(&mutation).is_err(), "{mutation}");
    }
}

// Expanding this shared 64-bit multiplication as a BDD would exceed
// the node limit. Its private result can be a fresh shared variable.
#[test]
fn common_prefix_preserves_even_private_results_and_overflow() {
    let proof = scalar("u64", "bool", "x * y > 255", "x * y >= 256").unwrap();
    assert_eq!(proof["symbolic_regions"], 1);
    assert!(description(&proof).contains("1 scalar region symbolically"));
    proved(Ok(proof));
    assert!(scalar("u64", "bool", "x * y > 255", "x * y >= 257").is_err());
    assert!(scalar("u8", "u8", "(x + 1) + y", "(x + 1) +% y").is_err());
}

fn control_proved(result: Result<Json, String>) -> Json {
    let report = result.unwrap();
    assert_eq!(report["method"], "core-control-v1");
    assert_eq!(report["domain"], "all");
    assert_eq!(report["status"], "proved");
    assert_ne!(report["teacher_digest"], report["candidate_digest"]);
    assert!(description(&report).contains("control flow"));
    report
}

#[test]
fn controls_cover_complementary_guards_nested_joins_and_scalar_returns() {
    let clamp = "if x > 255 {255u8} else {x as u8}";
    for replacement in [
        "if x <= 255 {x as u8} else {255u8}",
        "if x < 255 {x as u8} else {if x == 255 {x as u8} else {255u8}}",
        "if x > 255 {return 255;} x as u8",
        "if x < 256 {return x as u8;} 255u8",
    ] {
        let proof = control_proved(scalar("u64", "u8", clamp, replacement));
        assert_eq!(proof["teacher_branches"], 1);
        assert!(proof["decision_nodes"].as_u64().unwrap() > 0);
    }
    let proof = control_proved(scalar(
        "u8",
        "u8",
        "if x < 255 { x + 1 } else { 0u8 }",
        "x +% 1",
    ));
    assert_eq!(proof["teacher_branches"], 1);
    assert_eq!(proof["candidate_branches"], 0);
    control_proved(scalar("i8", "i8", "if x==y {y} else {x}", "x"));
    control_proved(scalar(
        "u8",
        "u8",
        "if x < y { x } else { y }",
        "if x == y { y } else { if x > y { y } else { x } }",
    ));
}

#[test]
fn changed_guard_boundary_path_result_or_checked_fault_cannot_hide_at_a_join() {
    let clamp = "if x > 255 {255u8} else {x as u8}";
    for bad in [
        "if x < 254 {x as u8} else {255u8}",
        "if x < 257 {x as u8} else {255u8}",
        "if x <= 255 {x as u8} else {if x == 257 {0u8} else {255u8}}",
        "if x > 256 {return 255;} x as u8",
        "if x <= 255 {y as u8} else {255u8}",
        "if x <= 255 {x as u8} else {x as u8}",
    ] {
        assert!(scalar("u64", "u8", clamp, bad).is_err(), "{bad}");
    }
    for bad in [
        "x + 1",
        "if x == 255 {return x+1;} x+1",
        "if x < 255 {x+1} else {y}",
    ] {
        assert!(
            scalar("u8", "u8", "if x<255 {x+1} else {0u8}", bad).is_err(),
            "{bad}"
        );
    }
}

#[test]
fn scalar_guards_preserve_recursive_calls_and_vector_effects_inside_loops() {
    let src = r#"
fn visit(x:u16) -> u8 decreases x {
    if x > 511 {return visit(x - 1);}
    if x > 255 {255u8} else {x as u8}
}
fn exact(x:&[u16]) -> Vec<u8> uses alloc {
    let mut out: Vec<u8> = vec_new();
    let mut i:usize = 0;
    while i < x.len() invariant i <= x.len() decreases x.len() - i {
        let v=visit(x[i]);
        let row=if v==255 {0u8} else {v+1};
        let ok=vec_try_reserve(&mut out,1);
        if !ok {return vec_new();}
        vec_push(&mut out,row);
        i = i + 1;
    }
    out
}
"#;
    let other = src
        .replace("visit", "helper")
        .replace("exact", "preview")
        .replace(
            "if x > 255 {255u8} else {x as u8}",
            "if x <= 255 { x as u8 } else {255u8}",
        )
        .replace("if v==255 {0u8} else {v+1}", "v +% 1");
    let check = |body: &str| compare(&format!("{src}\n{body}"));
    let report = control_proved(check(&other));
    assert_eq!(report["teacher_branches"], 2);
    assert_eq!(report["candidate_branches"], 1);
    for bad in [
        other.replace("v +% 1", "v + 1"),
        other.replace("255u8", "254u8"),
        other.replace("x - 1", "x - 2"),
        other.replace("out,1", "out,2"),
        other.replace("out,row", "out,v"),
        other.replace("i + 1", "i + 2"),
        other.replace("if !ok", "if ok"),
    ] {
        assert_ne!(bad, other);
        assert!(check(&bad).is_err(), "{bad}");
    }
}

#[test]
fn explicit_return_guard_can_share_an_effectful_continuation_only_on_the_false_edge() {
    let src = r#"
fn exact(x:u8) -> Vec<u8> uses alloc {
    let mut out:Vec<u8> = vec_new();
    let ready=vec_try_reserve(&mut out,1);
    if !ready {return vec_new();} else {vec_push(&mut out,x);return out;}
}
"#;
    let other = src
        .replace("exact", "preview")
        .replace("else {vec_push", "vec_push")
        .replace("return out;}", "return out;");
    let check = |body: &str| compare(&format!("{src}\n{body}"));
    let report = control_proved(check(&other));
    assert_eq!(report["return_guards"], 1);
    for bad in [
        other.replace("if !ready", "if ready"),
        other.replace("out,1", "out,2"),
        other.replace("out,x", "out,0"),
        other.replace("vec_push(&mut out,x);", ""),
    ] {
        assert!(check(&bad).is_err(), "{bad}");
    }
}

const STEP: &str = r#"
    if a <= 3 {return out;}
    if out.len() >= steps {return vec_new();}
    vec_push(&mut out, a);
    let nexta = a - 1;
    a = nexta;
    k = k + 1;
"#;

fn iteration(name: &str, before: &str, tail: &str) -> String {
    format!(
        r#"
fn {name}(x:u8, steps:usize) -> Vec<u8> uses alloc {{
    let mut out:Vec<u8> = vec_new();
    let ready = vec_try_reserve(&mut out, steps);
    if !ready {{return vec_new();}}
    let mut a=x;
    let mut k:usize=0;
    {before}
    while k < steps invariant k <= steps decreases steps-k {{
        {STEP}
        {tail}
    }}
    out
}}
"#
    )
}

fn guarded_step() -> String {
    format!("if k < steps {{ {} }}", STEP.replace("nexta", "fresh"))
}

#[test]
fn guarded_unrolling_and_peeling_preserve_odd_lengths_and_early_returns() {
    use makoto_core::IntTy;
    use makoto_interp::{Interpreter, Outcome, Value};
    for (peels, unrolls) in [(1, 0), (0, 1), (2, 2)] {
        let guard = guarded_step();
        let teacher = iteration("exact", &guard.repeat(peels), &guard.repeat(unrolls));
        let src = format!(
            "{teacher}\n{}\nfn main() {{}}",
            iteration("preview", "", "")
        );
        let p = check_linked_package_as(
            LanguageProfile::V0_2,
            &[("src/main.mkt", src.as_bytes())],
            &Options::default(),
            &[],
        )
        .unwrap()
        .program;
        let id = |name| FnId(p.fns.iter().position(|f| f.name.name == name).unwrap() as u32);
        let (a, b) = (id("exact"), id("preview"));
        let check = |u, v| prove(&p, u, v, &json!("all")).unwrap();
        let report = check(a, b);
        assert_eq!(report["method"], "core-loop-v1");
        assert_ne!(report["teacher_digest"], report["candidate_digest"]);
        assert!(description(&report).contains("every iteration count"));
        assert_eq!(report["teacher_peels"], peels);
        assert_eq!(report["teacher_unrolls"], unrolls);
        assert_eq!(report["teacher_loops"][0]["loop_index"], 0);
        assert_eq!(report["candidate_loops"], json!([]));
        assert_eq!(check(b, a)["candidate_loops"], report["teacher_loops"]);
        assert_eq!(check(a, b), report);

        let interp = Interpreter::new(&p).unwrap();
        let byte = |v| Value::int(v, IntTy::U8);
        for (x, n) in [
            (9, 0),
            (9, 1),
            (9, 2),
            (9, 3),
            (9, 5),
            (9, 6),
            (9, 7),
            (3, 1),
            (5, 4),
            (255, 511),
        ] {
            let args = [byte(x), Value::int(n, IntTy::Usize)];
            let expected = (0..n.min(x - 3)).map(|i| byte(x - i)).collect::<Vec<_>>();
            for f in [a, b] {
                let run = interp
                    .run_function(f, &args, &[], &mut std::io::sink())
                    .unwrap();
                assert!(fit::clean_run(&run));
                let Outcome::Returned(Value::Vec(rows, _)) = run.outcome else {
                    panic!("expected vector")
                };
                assert_eq!(rows, expected);
            }
        }
    }
}

#[test]
fn repeated_steps_bind_guards_state_arithmetic_and_effects() {
    let ordinary = iteration("preview", "", "");
    let copy = guarded_step();
    for bad in [
        copy.replace("k < steps", "k <= steps"),
        copy.replace("a <= 3", "a < 3"),
        copy.replace("return out;", "return vec_new();"),
        copy.replace("k + 1", "k + 2"),
        copy.replace("a - 1", "x - 1"),
        copy.replace("a - 1", "a + 255"),
        copy.replace("out, a", "out, x"),
        copy.replace("vec_push(&mut out, a);", ""),
        copy.replace(
            "vec_push(&mut out, a);",
            "vec_push(&mut out, a); vec_push(&mut out, a);",
        ),
        copy.replace("return out;", "break;"),
        format!("{copy} else {{ return vec_new(); }}"),
    ] {
        assert_ne!(bad, copy);
        for (prefix, suffix) in [("", bad.as_str()), (bad.as_str(), "")] {
            if !prefix.is_empty() && prefix.contains("break;") {
                continue;
            }
            let changed = iteration("exact", prefix, suffix);
            assert!(
                compare(&format!("{changed}{ordinary}")).is_err(),
                "{changed}"
            );
        }
    }
    // An unrolled step cannot borrow the first copy's temporary as
    // private state in place of a fresh binding.
    let shared = iteration("exact", "", &copy.replace("a <= 3", "nexta <= 3"));
    assert!(compare(&format!("{shared}{ordinary}")).is_err());
}

#[test]
fn rechecking_a_false_guard_must_not_repeat_an_allocation() {
    let source = format!(
        r#"
fn gate(i:usize,n:usize) -> bool uses alloc {{
    let mut tmp:Vec<u8> = vec_new();
    let ok = vec_try_reserve(&mut tmp,1);
    ok && i < n
}}
{}
{}
"#,
        iteration("exact", "", &guarded_step()),
        iteration("preview", "", "")
    );
    assert!(compare(&source.replace("k < steps", "gate(k,steps)")).is_err());
}

#[test]
fn loop_folding_composes_with_symbolic_branch_equivalence() {
    let doubled = iteration("exact", "", &guarded_step())
        .replace("a - 1", "if a == 0 { 255u8 } else { a - 1 }");
    let ordinary = iteration("preview", "", "").replace("a - 1", "a -% 1");
    let report = compare(&format!("{doubled}{ordinary}")).unwrap();
    assert_eq!(report["method"], "core-loop-v1");
    assert_eq!(report["teacher_unrolls"], 1);
    assert_eq!(report["teacher_branches"], 1);
    let bad = ordinary.replace("a -% 1", "a -% 2");
    assert!(compare(&format!("{doubled}{bad}")).is_err());
}

fn reductions(steps: &[&str], fused: bool) -> String {
    let mut body = String::from("let mut a=0u8; let mut b=0u8;");
    let width = if fused { steps.len() } else { 1 };
    for (k, chunk) in steps.chunks(width).enumerate() {
        let i = format!("idx{k}");
        let step = chunk.join("\n").replace("INDEX", &i);
        body.push_str(&format!(
            "let mut {i}:usize=0;
             while {i} < x.len() invariant {i}<=x.len() decreases x.len()-{i} {{
             {step} {i} = {i}+1; }}"
        ));
    }
    body
}

const SUMS: [&str; 2] = [
    "let sa=(a as u16)+(arr0[INDEX] as u16); a=if sa>255 {255u8} else {sa as u8};",
    "let sb=(b as u16)+(arr1[INDEX] as u16); b=if sb>255 {255u8} else {sb as u8};",
];

fn pool_pair(steps: &[&str]) -> String {
    let make = |name, fused| {
        let body = reductions(steps, fused);
        format!(
            "fn {name}(x:&[u8]) -> [u8;2] {{
        if x.len()>4096 {{return [0,0];}}
        let arr0=[7u8;4096]; let arr1=[9u8;4096];
        {body} [a,b] }}"
        )
    };
    format!("{}\n{}", make("exact", false), make("preview", true))
}

#[test]
fn fusion_proves_independent_graph_channels_and_retains_each_input_buffer() {
    let pair = pool_pair(&SUMS);
    let r = compare(&pair).unwrap();
    assert_eq!(r["method"], "core-fusion-v1");
    assert_eq!(r["domain"], "all");
    assert_eq!(
        r["teacher_fusions"],
        json!([{"function":0,"first_loop":0,
        "loops":2,"accumulators":2,"bounds_checks":2,"array_limit":4096}])
    );
    assert_eq!(r["candidate_fusions"], json!([]));
    assert_ne!(r["teacher_digest"], r["candidate_digest"]);
    assert_eq!(compare(&pair).unwrap(), r);
    for change in [
        pair.replacen("arr1[idx1]", "arr0[idx1]", 1),
        pair.replacen("idx1 < x.len()", "idx1 <= x.len()", 1),
        pair.replacen("idx1:usize=0", "idx1:usize=1", 1),
        pair.replacen("idx1+1", "idx1+2", 1),
        pair.replacen("255u8", "254u8", 1),
        pair.replacen("[a,b]", "[b,a]", 1),
        pair.replace("[9u8;4096]", "[9u8;4095]"),
        pair.replace("sb>255", "sb>256"),
    ] {
        assert_ne!(pair, change);
        assert!(compare(&change).is_err(), "{change}");
    }
}

#[test]
fn fusion_refuses_cross_reads_shared_writes_escaped_indices_and_faults() {
    for steps in [
        ["a = b +% arr0[INDEX];", SUMS[1]],
        [SUMS[0], "b = a +% arr1[INDEX];"],
        [SUMS[0], "a = a ^ arr1[INDEX];"],
        [SUMS[0], "b = b + arr1[INDEX];"],
        [SUMS[0], "b = b ^ arr1[INDEX+1];"],
        [
            SUMS[0],
            "let t = (b as u16) + (arr1[INDEX] as u16);
             let clipped = if t > 255 {255u8} else {t as u8};
             b = clipped ^ (t as u8);",
        ],
        [SUMS[0], "if b==8 {return [a,b];} b = b ^ arr1[INDEX];"],
    ] {
        assert!(compare(&pool_pair(&steps)).is_err(), "{steps:?}");
    }
    let pair = pool_pair(&SUMS).replacen("[a,b]", "[a,idx1 as% u8]", 1);
    assert!(compare(&pair).is_err());
    let calls = pool_pair(&[SUMS[0], "b = f(b,arr1[INDEX]);"]);
    assert!(compare(&format!("fn f(b:u8,x:u8)->u8{{b^x}}{calls}")).is_err());
}

#[test]
fn three_fused_slice_reductions_agree_on_empty_odd_and_long_inputs() {
    use makoto_core::IntTy;
    use makoto_interp::{Interpreter, Outcome, Value};
    let steps = [
        "a = a +% x[INDEX];",
        "b = b ^ x[INDEX];",
        "c = c | x[INDEX];",
    ];
    let code = |name, fused| {
        format!(
            "fn {name}(x:&[u8])->[u8;3] {{let mut c=0u8; {} [a,b,c]}}",
            reductions(&steps, fused)
        )
    };
    let src = format!(
        "{}\n{}\nfn main(){{}}",
        code("exact", false),
        code("preview", true)
    );
    let p = check_linked_package_as(
        LanguageProfile::V0_2,
        &[("src/main.mkt", src.as_bytes())],
        &Options::default(),
        &[],
    )
    .unwrap()
    .program;
    let id = |name| FnId(p.fns.iter().position(|f| f.name.name == name).unwrap() as u32);
    let (a, b) = (id("exact"), id("preview"));
    let r = prove(&p, b, a, &json!("all")).unwrap();
    assert_eq!(r["candidate_fusions"][0]["loops"], 3);
    assert_eq!(r["candidate_fusions"][0]["array_limit"], Json::Null);
    let interpreter = Interpreter::new(&p).unwrap();
    let byte = |v: u8| Value::int(v.into(), IntTy::U8);
    for n in [0, 1, 2, 3, 23, 255, 4097] {
        let xs = (0..n).map(|i| (i * 31 + 17) as u8).collect::<Vec<_>>();
        let args = [Value::Array(xs.iter().copied().map(byte).collect())];
        let expected = xs
            .iter()
            .fold([0u8; 3], |[a, b, c], x| [a.wrapping_add(*x), b ^ x, c | x]);
        for f in [a, b] {
            let run = interpreter
                .run_function(f, &args, &[], &mut std::io::sink())
                .unwrap();
            assert!(fit::clean_run(&run));
            assert_eq!(
                run.outcome,
                Outcome::Returned(Value::Array(expected.map(byte).to_vec()))
            );
        }
    }
}

#[test]
fn fusion_and_changed_reservation_schedule_require_explicit_success() {
    let code = |name, fused| {
        let body = reductions(&["a=a+%x[INDEX];", "b=b^x[INDEX];"], fused);
        let grow = "let more=vec_try_reserve(&mut out,1); if !more {return vec_new();}";
        let extra = if fused { grow } else { "" };
        let count = if fused { 1 } else { 2 };
        format!(
            "fn {name}(x:&[u8])->Vec<u8> uses alloc {{
            {body}
            let mut out:Vec<u8>=vec_new();
            let ok=vec_try_reserve(&mut out,{count});
            if !ok {{return vec_new();}}
            vec_push(&mut out,a); {extra} vec_push(&mut out,b); out }}"
        )
    };
    let src = format!(
        "{}\n{}\nfn main(){{}}",
        code("exact", false),
        code("preview", true)
    );
    let p = check_linked_package_as(
        LanguageProfile::V0_2,
        &[("src/main.mkt", src.as_bytes())],
        &Options::default(),
        &[],
    )
    .unwrap()
    .program;
    let id = |name| FnId(p.fns.iter().position(|f| f.name.name == name).unwrap() as u32);
    let check = |scope: &str| prove(&p, id("exact"), id("preview"), &json!(scope));
    assert!(check("all").is_err());
    let r = check("all-success").unwrap();
    assert_eq!(r["method"], "core-fusion-v1");
    assert_eq!(r["teacher_reservations"], 1);
    assert_eq!(r["candidate_reservations"], 2);
    assert_eq!(r["teacher_fusions"][0]["loops"], 2);
}

fn traversal(index: &str, extent: &str, body: &str) -> String {
    format!(
        "let mut {index}:usize=0;
        while {index} < {extent}.len()
          invariant {index}<={extent}.len() decreases {extent}.len()-{index}
        {{ {body} {index} = {index}+1; }}"
    )
}

// Exercise both a rewrite inside a common loop and fusion across the
// full Cartesian product. The latter must substitute both private counters.
fn nested_pair(perfect: bool) -> String {
    let make = |name: &str, fused: bool| {
        let first = if perfect { "x[i]" } else { "v" };
        let second = if !perfect {
            "v"
        } else if fused {
            "x[i]"
        } else {
            "x[k]"
        };
        let column = if fused { "j" } else { "l" };
        let a = format!("a = a +% ({first} ^ y[j]);");
        let b = format!("b = b ^ ({second} +% y[{column}]);");
        let prefix = if perfect { "" } else { "let v=x[i];" };
        let loops = if fused {
            let both = traversal("j", "y", &format!("{a}{b}"));
            traversal("i", "x", &format!("{prefix}{both}"))
        } else {
            let left = traversal("j", "y", &a);
            let right = traversal("l", "y", &b);
            if perfect {
                traversal("i", "x", &left) + &traversal("k", "x", &right)
            } else {
                traversal("i", "x", &format!("{prefix}{left}{right}"))
            }
        };
        format!(
            "fn {name}(x:&[u8],y:&[u8])->[u8;2] {{
            let mut a=0u8; let mut b=0u8; {loops} [a,b] }}"
        )
    };
    format!("{}\n{}", make("exact", false), make("preview", true))
}

#[test]
fn nested_fusion_preserves_rectangles_including_zero_width_and_height() {
    use makoto_core::IntTy;
    use makoto_interp::{Interpreter, Outcome, Value};
    for perfect in [false, true] {
        let src = format!("{}\nfn main(){{}}", nested_pair(perfect));
        let p = check_linked_package_as(
            LanguageProfile::V0_2,
            &[("src/main.mkt", src.as_bytes())],
            &Options::default(),
            &[],
        )
        .unwrap()
        .program;
        let id = |name| FnId(p.fns.iter().position(|f| f.name.name == name).unwrap() as u32);
        let (a, b) = (id("exact"), id("preview"));
        let r = prove(&p, a, b, &json!("all")).unwrap();
        assert_eq!(r["method"], "core-nested-fusion-v1");
        let site = &r["teacher_fusions"][0];
        assert_eq!(site["depth"], 2);
        assert_eq!(
            site["levels"].as_u64().unwrap_or(1),
            if perfect { 2 } else { 1 }
        );
        assert_eq!(site["bounds_checks"], if perfect { 4 } else { 2 });
        assert_eq!(r["candidate_fusions"], json!([]));
        assert_eq!(prove(&p, a, b, &json!("all")).unwrap(), r);
        let interpreter = Interpreter::new(&p).unwrap();
        let byte = |v: u8| Value::int(v.into(), IntTy::U8);
        let array = |xs: &[u8]| Value::Array(xs.iter().copied().map(byte).collect());
        let xs = [254u8, 1, 50];
        let ys = [91u8, 255, 35, 0, 8];
        for (m, n) in [(0, 0), (0, 5), (3, 0), (1, 1), (1, 5), (3, 2), (3, 5)] {
            let args = [array(&xs[..m]), array(&ys[..n])];
            let mut left = 0u8;
            let mut right = 0u8;
            for &x in &xs[..m] {
                for &y in &ys[..n] {
                    left = left.wrapping_add(x ^ y);
                    right ^= x.wrapping_add(y);
                }
            }
            for f in [a, b] {
                let run = interpreter
                    .run_function(f, &args, &[], &mut std::io::sink())
                    .unwrap();
                assert!(fit::clean_run(&run));
                assert_eq!(run.outcome, Outcome::Returned(array(&[left, right])));
            }
        }
    }
}

#[test]
fn nested_fusion_checks_each_axis_state_flow_and_side_effects() {
    let pair = nested_pair(true);
    for (from, to) in [
        ("k < x.len()", "k < y.len()"),
        ("l < y.len()", "l < x.len()"),
        ("k:usize=0", "k:usize=1"),
        ("l:usize=0", "l:usize=1"),
        ("k = k+1", "k = k+2"),
        ("l = l+1", "l = l+2"),
        ("x[k]", "x[l]"),
        ("x[k]", "x[i]"),
        ("x[k]", "x[k+1]"),
        ("x[k] +% y[l]", "x[k] + y[l]"),
        ("x[k]", "a"),
        ("x[i]", "b"),
        ("b = b ^", "a = a ^"),
        ("k = k+1", "b = b +% 1; k = k+1"),
        ("k = k+1", "if y.len()==0 { b=42u8; } k = k+1"),
        ("b = b ^", "if b > 10 {return [a,b];} b = b ^"),
        ("[a,b]", "[k as% u8,b]"),
        ("y[j]", "y[i]"),
    ] {
        let change = pair.replacen(from, to, 1);
        assert_ne!(change, pair);
        assert!(compare(&change).is_err(), "{from} -> {to}");
    }
    let inner = nested_pair(false);
    for (from, to) in [
        ("v +% y[l]", "a +% y[l]"),
        ("i = i+1", "b = b ^ (l as% u8); i = i+1"),
        ("i = i+1", "i = i+2"),
        ("let v=x[i]", "let v=x[0]"),
    ] {
        let change = inner.replacen(from, to, 1);
        assert_ne!(change, inner);
        assert!(compare(&change).is_err(), "{from} -> {to}");
    }
}

#[test]
fn nested_fusion_keeps_bounds_faults_at_the_same_position() {
    let pair = nested_pair(true).replace(
        "let mut a=0u8;",
        "let u=[2u8;3]; let v=[5u8;3]; let mut a=0u8;",
    );
    // Non-source reads are accepted on the innermost dimension only,
    // with a common first possible bounds fault on the two traversals.
    let inner = pair
        .replace("^ y[j]", "^ u[j]")
        .replace("+% y[l]", "+% v[l]")
        .replace("+% y[j]", "+% v[j]");
    let proof = compare(&inner).unwrap();
    assert_eq!(proof["teacher_fusions"][0]["array_limit"], 3);
    assert!(compare(&inner.replace("[5u8;3]", "[5u8;2]")).is_err());
    let outer = pair
        .replace("x[i] ^", "u[i] ^")
        .replace("x[k] +%", "v[k] +%")
        .replace("x[i] +%", "v[i] +%");
    assert!(compare(&outer).is_err());
    // With an empty y, hoisting a possibly faulting read into the
    // outer loop adds an operation where the original performs none.
    let hoisted = inner.replacen("let mut l:", "let unused=v[k]; let mut l:", 1);
    assert!(compare(&hoisted).is_err());
}

const PRODUCE: &str = "tmp[I] = x[I] +% v;";
const CONSUME: &str = "acc = acc +% tmp[I];";

fn pipeline(nested: bool, write: &str, read: &str) -> String {
    let make = |name: &str, fused: bool| {
        let write = write.replace('I', "i");
        let loops = if fused {
            traversal("i", "x", &format!("{write} {}", read.replace('I', "i")))
        } else {
            traversal("i", "x", &write) + &traversal("j", "x", &read.replace('I', "j"))
        };
        let body = if nested {
            traversal("k", "y", &format!("let v=y[k]; {loops}"))
        } else {
            format!("let v=7u8; {loops}")
        };
        format!(
            "fn {name}(x:&[u8], y:&[u8])->u8 {{
            if x.len()>8 {{return 0;}}
            let mut tmp=[0u8;8];
            let mut acc=0u8;
            {body}
            acc }}"
        )
    };
    format!("{}\n{}", make("exact", false), make("preview", true))
}

#[test]
fn dependent_fusion_preserves_producer_order_across_empty_and_reused_buffers() {
    use makoto_core::IntTy;
    use makoto_interp::{Interpreter, Outcome, Value};
    for nested in [false, true] {
        let src = format!("{}\nfn main(){{}}", pipeline(nested, PRODUCE, CONSUME));
        let p = check_linked_package_as(
            LanguageProfile::V0_2,
            &[("src/main.mkt", src.as_bytes())],
            &Options::default(),
            &[],
        )
        .unwrap()
        .program;
        let id = |name| FnId(p.fns.iter().position(|f| f.name.name == name).unwrap() as u32);
        let (a, b) = (id("exact"), id("preview"));
        let r = prove(&p, a, b, &json!("all")).unwrap();
        assert_eq!(r["method"], "core-dependent-fusion-v1");
        let site = &r["teacher_fusions"][0];
        assert_eq!(
            site["depth"].as_u64().unwrap_or(1),
            if nested { 2 } else { 1 }
        );
        assert_eq!(site["dependencies"], 1);
        assert_eq!(site["loops"], 2);
        assert_eq!(site["accumulators"], 1);
        assert_eq!(site["bounds_checks"], 3);
        assert_eq!(site["array_limit"], 8);
        assert_eq!(r["candidate_fusions"], json!([]));
        assert_eq!(prove(&p, a, b, &json!("all")).unwrap(), r);
        let reverse = prove(&p, b, a, &json!("all")).unwrap();
        assert_eq!(reverse["candidate_fusions"], r["teacher_fusions"]);
        let interpreter = Interpreter::new(&p).unwrap();
        let byte = |v: u8| Value::int(v.into(), IntTy::U8);
        let array = |xs: &[u8]| Value::Array(xs.iter().copied().map(byte).collect());
        let xs = [254u8, 0, 127, 1, 2, 3, 4, 255, 20];
        let ys = [1u8, 7, 255];
        for (m, n) in [(0, 0), (3, 0), (0, 2), (1, 1), (3, 2), (8, 3), (9, 1)] {
            let args = [array(&xs[..m]), array(&ys[..n])];
            let mut expected = 0u8;
            if m <= 8 {
                let offsets: &[u8] = if nested { &ys[..n] } else { &[7] };
                for &v in offsets {
                    for &x in &xs[..m] {
                        expected = expected.wrapping_add(x.wrapping_add(v));
                    }
                }
            }
            for f in [a, b] {
                let run = interpreter
                    .run_function(f, &args, &[], &mut std::io::sink())
                    .unwrap();
                assert!(fit::clean_run(&run));
                assert_eq!(run.outcome, Outcome::Returned(byte(expected)));
            }
        }
    }
}

#[test]
fn dependent_fusion_excludes_back_edges_index_changes_and_escaping_storage() {
    // Apply the same change to both schedules. The individual statements
    // still match, so only the legality of the reordering can distinguish them.
    for (write, read) in [
        ("tmp[I] = x[I] +% acc;", CONSUME),
        ("tmp[I] = tmp[I] +% x[I];", CONSUME),
        ("tmp[I+1] = x[I];", CONSUME),
        ("tmp[I] = x[I] + v;", CONSUME),
        ("if v==1 {return acc;} tmp[I]=x[I];", CONSUME),
        (PRODUCE, "acc = acc +% tmp[I+1];"),
        (PRODUCE, "acc = acc +% tmp[0];"),
        (PRODUCE, "acc = acc +% tmp[x.len()-I-1];"),
        (PRODUCE, "acc = acc +% tmp[I] +% tmp[I+1];"),
        (PRODUCE, "acc = acc + tmp[I];"),
    ] {
        let pair = pipeline(true, write, read);
        assert!(compare(&pair).is_err(), "{write} {read}");
    }
    let pair = pipeline(true, PRODUCE, CONSUME);
    let call = pipeline(true, "tmp[I] = add(x[I],v);", CONSUME);
    assert!(compare(&format!("fn add(x:u8,v:u8)->u8{{x+%v}} {call}")).is_err());
    for (from, to) in [
        ("acc }", "acc ^ tmp[0] }"),
        ("k = k+1", "acc=acc^(i as% u8); k = k+1"),
        ("let v=y[k];", "let prior=tmp; let v=y[k];"),
        ("let v=y[k];", "let v=y[k]; tmp[0]=v;"),
        ("k = k+1", "acc=acc+%tmp[0]; k = k+1"),
    ] {
        let changed = pair.replace(from, to);
        assert_ne!(changed, pair);
        assert!(compare(&changed).is_err(), "{changed}");
    }
    for (from, to) in [
        ("y[k]", "y[0]"),
        ("j < x.len()", "j < y.len()"),
        ("j = j+1", "j = j+2"),
        ("tmp[i] = x[i] +% v", "tmp[i] = x[i] ^ v"),
    ] {
        let changed = pair.replacen(from, to, 1);
        assert_ne!(changed, pair);
        assert!(compare(&changed).is_err(), "{changed}");
    }
}

#[test]
fn dependent_fusion_composes_with_both_reservation_policies() {
    // Multiple uses are still one producer-to-consumer dependency.
    let pair = pipeline(true, PRODUCE, "acc = (acc +% tmp[I]) ^ tmp[I];");
    let result = "let mut out:Vec<u8>=vec_new();
                  let ready=vec_try_reserve(&mut out,1);
                  if !ready {return vec_new();}
                  vec_push(&mut out,acc); out }";
    let extra = "let extra=vec_try_reserve(&mut out,1);
                 if !extra {return vec_new();} vec_push(";
    let src = pair
        .replace("->u8 {", "->Vec<u8> uses alloc {")
        .replace("return 0;", "return vec_new();")
        .replace("acc }", result)
        .replacen("vec_push(", extra, 1);
    let report = compare(&src).unwrap();
    assert_eq!(report["method"], "core-dependent-fusion-v1");
    assert_eq!(report["teacher_fusions"][0]["dependencies"], 1);
    assert_eq!(report["teacher_elided_reservations"], 1);
    assert_eq!(report["candidate_elided_reservations"], 0);
    let changed = src.replace(
        "let extra=vec_try_reserve(&mut out,1)",
        "let extra=vec_try_reserve(&mut out,2)",
    );
    assert!(compare(&changed).is_err());
    let src = format!("{changed}\nfn main(){{}}");
    let p = check_linked_package_as(
        LanguageProfile::V0_2,
        &[("src/main.mkt", src.as_bytes())],
        &Options::default(),
        &[],
    )
    .unwrap()
    .program;
    let id = |name| FnId(p.fns.iter().position(|f| f.name.name == name).unwrap() as u32);
    let report = prove(&p, id("exact"), id("preview"), &json!("all-success")).unwrap();
    assert_eq!(report["method"], "core-dependent-fusion-v1");
    assert_eq!(report["allocation"], "successful");
}

#[test]
fn dependent_fusion_does_not_zip_whole_nests_that_reuse_the_same_row() {
    let left = traversal("i", "x", "tmp[i]=x[i]+%y[k];");
    let right = traversal("j", "x", "acc=acc+%tmp[j];");
    let split = traversal("k", "y", &left) + &traversal("l", "y", &right);
    let fused = traversal(
        "k",
        "y",
        &traversal("i", "x", "tmp[i]=x[i]+%y[k]; acc=acc+%tmp[i];"),
    );
    let make = |name: &str, body: &str| {
        format!(
            "fn {name}(x:&[u8], y:&[u8])->u8 {{
        if x.len()>8 {{return 0;}} let mut tmp=[0u8;8]; let mut acc=0u8; {body} acc }}"
        )
    };
    assert!(compare(&format!(
        "{}\n{}",
        make("exact", &split),
        make("preview", &fused)
    ))
    .is_err());
}

#[test]
fn order_laws_range_over_enum_payloads_and_tags_including_inactive_fields() {
    use makoto_core::refinement::{prove_with, Laws, Mode, Options};
    let (p, a, b) = pair(
        r#"
        #[derive(Copy)]
        enum Answer { Timeout, Missing, Found(u8) }
        fn exact(x: Answer) -> Answer { x }
        fn preview(x: Answer) -> Answer {
            match x {
                Answer::Timeout => Answer::Missing,
                Answer::Missing => Answer::Missing,
                Answer::Found(k) => Answer::Found(k),
            }
        }
        fn prefer(a: Answer, b: Answer) -> bool {
            match a {
                Answer::Timeout => true,
                Answer::Missing => match b {
                    Answer::Timeout => false,
                    _ => true,
                },
                Answer::Found(k) => match b {
                    Answer::Found(j) => k <= j,
                    _ => false,
                },
            }
        }
        fn broken(a: Answer, b: Answer) -> bool {
            match b {
                Answer::Found(k) => k != 42,
                _ => true,
            }
        }
    "#,
    );
    let id = |name| FnId(p.fns.iter().position(|f| f.name.name == name).unwrap() as u32);
    let config = Options {
        laws: Laws::TotalOrder,
        ..Default::default()
    };
    let proof = prove_with(&p, a, b, Mode::Strict(id("prefer")), &config).unwrap();
    assert_eq!(proof["strict_witness"]["inputs"][0]["variant"], 0);
    let e = prove_with(&p, a, b, Mode::Behavioral(id("broken")), &config).unwrap_err();
    assert!(e.contains("reflexivity") && e.contains("42"), "{e}");
}
