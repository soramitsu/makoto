//! Lowering rules of `kotowari/03-core.md`, each on a minimal program, compared with the
//! `makoto_validate::pretty` rendering checked in here; plus item-table order, numbering and
//! determinism.

mod common;

use common::*;
use makoto_core::*;

#[track_caller]
fn assert_fn(src: &str, qname: &str, expected: &str) {
    let o = ok(src);
    let got = pretty_fn(&o.program, qname);
    assert_eq!(got.trim_end(), expected.trim_end(), "\n--- got ---\n{got}");
}

const PRINT: &str = "fn p(x: u8) -> u8 uses io { print_uint(x as u64); x }\nfn main() {}\n";

#[test]
fn unroll_encodes_only_the_annotated_loop() {
    let source = "fn main() { let mut i: u8 = 3; #[unroll] while i > 0 decreases i as int { i -= 1; }
                             while i > 0 decreases i as int { i -= 1; } }";
    let program = ok(source).program;
    let main = program.fns.iter().find(|f| f.name == QName::new("main", "main")).unwrap();
    let hints: Vec<bool> = main.body.as_ref().unwrap().iter()
        .filter_map(|s| match s.kind {
            StmtKind::While { unroll, .. } => Some(unroll),
            _ => None,
        })
        .collect();
    assert_eq!(hints, [true, false]);
    let json = program.to_canonical_json().unwrap();
    assert_eq!(json.matches("\"unroll\":true").count(), 1);
    assert!(!json.contains("\"unroll\":false"));
    assert!(!ok(&source.replace("#[unroll]", "")).program.to_canonical_json().unwrap().contains("unroll"));
}

#[test]
fn inline_always_is_recorded_on_the_implementation() {
    let output = ok_files(&[
        ("src/main.mkt", "mod math; fn main() -> u8 { math::value() }"),
        ("src/math.spec.mkt", "pub fn value() -> u8 ensures result == 1;"),
        ("src/math.mkt", "#[inline(always)] pub fn value() -> u8 { 1 }"),
    ]);
    let mut program = output.program;
    let annotated: Vec<_> = program.fns.iter().filter(|f| f.inline_always).collect();
    assert_eq!(annotated.len(), 1);
    assert_eq!(annotated[0].name, QName::new("math", "value"));
    assert!(program.to_canonical_json().unwrap().contains("\"inline_always\":true"));
    for f in &mut program.fns {
        f.inline_always = false;
    }
    assert!(!program.to_canonical_json().unwrap().contains("inline_always"));
}

#[test]
fn array_updates_preserve_length_and_still_coerce_to_sequences() {
    ok("spec fn replace(a: [u8; 2]) -> [u8; 2] { a.update(0, 1).update(1, 2) }
        spec fn view(a: [u8; 2]) -> Seq<u8> { a.update(0, 1) }
        fn main() {}");
}

#[test]
fn bounds_check_before_the_right_hand_side_and_compound_assignment() {
    let src = format!("{PRINT}fn idx(a: &mut [u8], i: usize) uses io {{ a[i] = {{ print_bool(true); 0 }}; a[i] += p(4); }}");
    assert_fn(
        &src,
        "main::idx",
        "fn #7 main::idx(&mut a#0: [u8], i#1: usize) -> ()
  uses io
  locals
    %t0#2: usize
    %t1#3: usize
    %t2#4: u8
    %t3#5: u8
    %t4#6: u8
  {
    s0: let %t0#2 = bounds_check(i#1 < len(a#0))
    s1: call @builtin::print_bool(true)
    s2: a#0[%t0#2] := 0u8
    s3: let %t1#3 = bounds_check(i#1 < len(a#0))
    s4: let %t2#4 = load a#0[%t1#3]
    s5: let %t3#5 = call main::p(4u8)
    s6: let %t4#6 = %t2#4 + %t3#5
    s7: a#0[%t1#3] := %t4#6
    s8: return
  }",
    );
}

#[test]
fn evaluation_order_of_calls_and_struct_literals() {
    let src = format!("{PRINT}struct S {{ x: u8, y: u8 }}\nfn order() uses io {{ let s = S {{ y: p(3), x: p(1) }}; let t = p(p(2)) + p(4); }}");
    assert_fn(
        &src,
        "main::order",
        "fn #7 main::order() -> ()
  uses io
  locals
    %t0#0: u8
    %t1#1: u8
    s#2: main::S
    %t2#3: u8
    %t3#4: u8
    %t4#5: u8
    t#6: u8
  {
    s0: let %t0#0 = call main::p(3u8)
    s1: let %t1#1 = call main::p(1u8)
    s2: let s#2 = main::S { %t1#1, %t0#0 }
    s3: let %t2#3 = call main::p(2u8)
    s4: let %t3#4 = call main::p(%t2#3)
    s5: let %t4#5 = call main::p(4u8)
    s6: let t#6 = %t3#4 + %t4#5
    s7: return
  }",
    );
}

#[test]
fn fresh_call_destinations_even_when_discarded() {
    let src = format!("{PRINT}fn calls() uses io {{ p(5); }}");
    assert_fn(
        &src,
        "main::calls",
        "fn #7 main::calls() -> ()
  uses io
  locals
    %t0#0: u8
  {
    s0: let %t0#0 = call main::p(5u8)
    s1: return
  }",
    );
}

#[test]
fn short_circuit_operators_are_control_flow() {
    assert_fn(
        "fn short(a: bool, b: bool) -> bool { a && b || !a }\nfn main() {}",
        "main::short",
        "fn #5 main::short(a#0: bool, b#1: bool) -> bool
  locals
    %t0#2: bool
    %t1#3: bool
    %t2#4: bool
  {
    s0: if a#0 {
      s1: let %t0#2 = b#1
    } else {
      s2: let %t0#2 = false
    }
    s3: if %t0#2 {
      s4: let %t1#3 = true
    } else {
      s5: let %t2#4 = !a#0
      s6: let %t1#3 = %t2#4
    }
    s7: return %t1#3
  }",
    );
}

#[test]
fn if_and_match_expressions_bind_a_result_temporary() {
    assert_fn(
        "fn ifm(c: bool, o: Option<u8>) -> u8 { let x: u8 = if c { 1 } else { 2 }; let y = match o { Some(v) => v, None => 0 }; x + y }\nfn main() {}",
        "main::ifm",
        "fn #5 main::ifm(c#0: bool, o#1: Option<u8>) -> u8
  locals
    %t0#2: u8
    x#3: u8
    %t1#4: u8
    v#5: u8
    y#6: u8
    %t2#7: u8
  {
    s0: if c#0 {
      s1: let %t0#2 = 1u8
    } else {
      s2: let %t0#2 = 2u8
    }
    s3: let x#3 = %t0#2
    s4: switch o#1 {
      Some(v#5) => {
        s5: let %t1#4 = v#5
      }
      None => {
        s6: let %t1#4 = 0u8
      }
    }
    s7: let y#6 = %t1#4
    s8: let %t2#7 = x#3 + y#6
    s9: return %t2#7
  }",
    );
}

#[test]
fn explicit_returns_and_unit_fall_through() {
    assert_fn(
        "fn f(c: bool) -> u8 { if c { return 1; } 2 }\nfn g() {}\nfn main() {}",
        "main::f",
        "fn #5 main::f(c#0: bool) -> u8
  {
    s0: if c#0 {
      s1: return 1u8
    } else {
    }
    s2: return 2u8
  }",
    );
    assert_fn("fn f(c: bool) -> u8 { 1 }\nfn g() {}\nfn main() {}", "main::g", "fn #6 main::g() -> ()\n  {\n    s0: return\n  }");
}

#[test]
fn refinements_are_explicit_coercions_and_expanded_clauses() {
    let src = "type Pct = u8 where self <= 100;
type Small = Pct where self <= 10;
fn refine(x: Small, y: &mut Pct, z: u8) -> Pct ensures result <= 100 { let q: Pct = z; let w = x; y = q; w }
fn main() {}";
    assert_fn(
        src,
        "main::refine",
        "fn #5 main::refine(x#0: main::Small, &mut y#1: main::Pct, z#2: u8) -> main::Pct
  requires [refinement] (int(coerce<u8>(x#0)) <= 100)
  requires [refinement] (int(coerce<main::Pct>(x#0)) <= 10)
  requires [refinement] (int(coerce<u8>(y#1)) <= 100)
  ensures [refinement] (int(coerce<u8>(result)) <= 100)
  ensures [refinement] (int(coerce<u8>(y#1)) <= 100)
  ensures (int(result) <= 100)
  locals
    q#3: main::Pct
    w#4: main::Small
    %t0#5: main::Pct
  {
    s0: let q#3 = coerce(z#2)
    s1: let w#4 = x#0
    s2: y#1 := q#3
    s3: let %t0#5 = coerce(w#4)
    s4: return %t0#5
  }",
    );
}

#[test]
fn constants_are_literal_trees_inlined_at_their_uses() {
    let src = "type Pct = u8 where self <= 100;
struct P { x: u8, y: Pct }
const ORIGIN: P = P { x: 0, y: 7 };
const PS: [Pct; 2] = [1, 2];
const N: usize = 1 + 2;
const R: [u8; 0] = [0u8; 0];
fn consts() -> u8 { let a: [Pct; 2] = PS; let b = PS; let o = ORIGIN; let r = R; o.x }
fn main() {}";
    let o = ok(src);
    let p = &o.program;
    let consts: Vec<String> = p.consts.iter().map(|c| format!("{} = {}", c.name, makoto_validate::pretty::spec(p, &[], &c.value))).collect();
    assert_eq!(
        consts,
        vec![
            "main::ORIGIN = main::P { 0u8, coerce<main::Pct>(7u8) }",
            "main::PS = [coerce<main::Pct>(1u8), coerce<main::Pct>(2u8)]",
            "main::N = 3usize",
            "main::R = []",
        ]
    );
    assert_fn(
        src,
        "main::consts",
        "fn #5 main::consts() -> u8
  locals
    %t0#0: main::Pct
    %t1#1: main::Pct
    a#2: [main::Pct; 2]
    b#3: [u8; 2]
    %t2#4: main::Pct
    o#5: main::P
    r#6: [u8; 0]
    %t3#7: u8
  {
    s0: let %t0#0 = coerce(1u8)
    s1: let %t1#1 = coerce(2u8)
    s2: let a#2 = [%t0#0, %t1#1]
    s3: let b#3 = [1u8, 2u8]
    s4: let %t2#4 = coerce(7u8)
    s5: let o#5 = main::P { 0u8, %t2#4 }
    s6: let r#6 = []
    s7: let %t3#7 = load o#5.x
    s8: return %t3#7
  }",
    );
    // In specifications a use is the literal tree too.
    let o = ok("const C: u8 = 3;\nfn f(x: u8) requires x == C {}\nfn main() {}");
    let f = &o.program.fns[5];
    assert_eq!(makoto_validate::pretty::spec(&o.program, &f.locals, &f.requires[0].prop), "(x#0 == 3u8)");
}

#[test]
fn shadowing_and_numbering() {
    assert_fn(
        "fn shadow(x: u8) -> u8 { let x = x + 1; let x = x + 1; x }\nfn main() {}",
        "main::shadow",
        "fn #5 main::shadow(x#0: u8) -> u8
  locals
    x'1#1: u8
    x'2#2: u8
  {
    s0: let x'1#1 = x#0 + 1u8
    s1: let x'2#2 = x'1#1 + 1u8
    s2: return x'2#2
  }",
    );
}

#[test]
fn a_loop_whose_head_never_falls_through() {
    assert_fn(
        "fn head() -> u8 { while ({ return 1; }) decreases 0 {} }\nfn main() {}",
        "main::head",
        "fn #5 main::head() -> u8
  {
    s0: while {
      s1: return 1u8
    } test false
      decreases 0
    do {
    }
  }",
    );
}

#[test]
fn comparison_chains_and_mixed_equality() {
    let o = ok("fn chain(a: u8, b: u16, ghost c: int) requires 1 < c <= 5 < 10 requires a <= b < c requires a == b && c == a && a == a {}\nfn main() {}");
    let f = &o.program.fns[5];
    let r: Vec<String> = f.requires.iter().map(|c| makoto_validate::pretty::spec(&o.program, &f.locals, &c.prop)).collect();
    assert_eq!(
        r,
        vec![
            // Strict lets of all operands, binders named `chain`, right-nested conjunction.
            "(let chain$0: int = 1; (let chain$1: int = c#2; (let chain$2: int = 5; (let chain$3: int = 10; ((chain$0 < chain$1) && ((chain$1 <= chain$2) && (chain$2 < chain$3)))))))",
            "(let chain$4: u8 = a#0; (let chain$5: u16 = b#1; (let chain$6: int = c#2; ((int(chain$4) <= int(chain$5)) && (int(chain$5) < chain$6)))))",
            // `Lift` exactly on the operands of a mixed `==` whose type is not `int`.
            "(((int(a#0) == int(b#1)) && (c#2 == int(a#0))) && (a#0 == a#0))",
        ]
    );
    // Each synthetic `Let` carries its operand's span.
    let SpecKind::Let(_, v, _) = &f.requires[1].prop.kind else { panic!() };
    assert_eq!(f.requires[1].prop.span, v.span);
}

#[test]
fn bounded_quantifiers_keep_their_range_and_arrays_are_viewed() {
    let o = ok("fn quant(a: &[u32], b: [u8; 2]) ensures forall |i in 0..a.len(), j in i..a.len()| a[i] <= a[j] ensures b == [1, 2] && exists |k: u8| k == b[0] {}\nfn main() {}");
    let f = &o.program.fns[5];
    let e: Vec<String> = f.ensures.iter().map(|c| makoto_validate::pretty::spec(&o.program, &f.locals, &c.prop)).collect();
    assert_eq!(
        e,
        vec![
            "(forall |i$0 in 0..view(a#0).len(), j$1 in $0..view(a#0).len()| (int(view(a#0)[i$0]) <= int(view(a#0)[j$1])))",
            "((view(b#1) == view([1u8, 2u8])) && (exists |k$2: u8| (k$2 == view(b#1)[0])))",
        ]
    );
}

#[test]
fn reads_of_a_local_are_captured_before_a_later_write() {
    assert_fn(
        "fn lazy() -> u8 { let mut x: u8 = 1; let y = x + { x = 10; 1 }; y }\nfn main() {}",
        "main::lazy",
        "fn #5 main::lazy() -> u8
  locals
    x#0: u8 mut
    %t0#1: u8
    y#2: u8
  {
    s0: let x#0 = 1u8
    s1: let %t0#1 = x#0
    s2: x#0 := 10u8
    s3: let y#2 = %t0#1 + 1u8
    s4: return y#2
  }",
    );
}

#[test]
fn ghost_and_proof_statements() {
    let src = "lemma l(s: Seq<u8>, i: int) requires 0 <= i < s.len() {}
fn f(a: &mut [u8]) requires a.len() > 0 {
    ghost let before = a;
    a[0] = 1;
    proof {
        l(before, 0);
        let n = before.len();
        if n > 1 { assert n >= 2; } else { assert n == 1 by arith; }
    }
    assert forall |i in 0..1| i == 0 ==> a[i] == 1 by { assert a[0] == 1; };
}
fn main() {}";
    assert_fn(
        src,
        "main::f",
        "fn #5 main::f(&mut a#0: [u8]) -> ()
  requires (view(a#0).len() > 0)
  locals
    before#1: Seq<u8> ghost
    %t0#2: usize
    n#3: int ghost
  {
    s0: ghost let before#1 = view(a#0)
    s1: let %t0#2 = bounds_check(0usize < len(a#0))
    s2: a#0[%t0#2] := 1u8
    s3: ghost main::l(before#1, 0)
    s4: ghost let n#3 = before#1.len()
    s5: ghost if (n#3 > 1) {
      s6: ghost assert (n#3 >= 2)
    } else {
      s7: ghost assert (n#3 == 1) by arith
    }
    s8: ghost assert forall |i$0 in 0..1| ($0 == 0) ==> (view(a#0)[$0] == 1u8) by {
      s9: ghost assert (view(a#0)[0] == 1u8)
    }
    s10: return
  }",
    );
}

#[test]
fn item_tables_files_and_examples() {
    let files = [
        ("src/main.mkt", "mod b;\nmod a;\nuse a::f;\nfn main() {}\nfn z() {}\nexample z();"),
        ("src/a.mkt", "pub fn f() {}\npub fn g() {}\nexample g();"),
        ("src/a.spec.mkt", "pub fn g() ensures true;\nexample g() != ();"),
        ("src/a.proof.mkt", "pub lemma l() {}"),
        ("src/b.mkt", "pub spec fn s() -> int { 1 }"),
    ];
    let o = ok_files(&files);
    let p = &o.program;
    // Files in byte order of their paths.
    assert_eq!(p.files, vec!["src/a.mkt", "src/a.proof.mkt", "src/a.spec.mkt", "src/b.mkt", "src/main.mkt"]);
    // The five intrinsic records first.
    for (k, i) in makoto_validate::build::INTRINSICS.iter().enumerate() {
        assert_eq!(p.fns[k], makoto_validate::build::intrinsic_func(*i));
    }
    // Module order (root, then the `mod` order), then role order (spec, impl, proof); a
    // contract declaration orders its function.
    let names: Vec<String> = p.fns[5..].iter().map(|f| f.name.to_string()).collect();
    assert_eq!(names, vec!["main::main", "main::z", "a::g", "a::f"]);
    let ex: Vec<(String, bool)> = p.examples.iter().map(|e| (e.name.to_string(), e.positive)).collect();
    assert_eq!(
        ex,
        vec![("main::@example1".to_string(), true), ("a::@example1".to_string(), false), ("a::@example2".to_string(), true)]
    );
    assert_eq!(p.entry, Some(FnId(5)));
    // Driver facts.
    assert_eq!(o.public_without_contract, vec![QName::new("a", "f")]);
    let ifs: Vec<(String, Option<String>)> = o.interfaces.iter().map(|i| (i.module.clone(), i.spec_file.clone())).collect();
    assert_eq!(ifs, vec![("main".into(), None), ("b".into(), None), ("a".into(), Some("src/a.spec.mkt".into()))]);
    assert_eq!(o.examples[1].callee_name, QName::new("a", "g"));
}

#[test]
fn interface_dependencies_of_spec_files() {
    let files = [
        ("src/main.mkt", "mod a;\nmod b;\nfn main() {}"),
        ("src/a.spec.mkt", "use b::T;\npub spec fn s(x: T) -> bool { b::t(x) }"),
        ("src/a.mkt", ""),
        ("src/b.spec.mkt", "pub type T = u8;\npub spec fn t(x: T) -> bool { x > 0 }"),
        ("src/b.mkt", ""),
    ];
    let o = ok_files(&files);
    let a = o.interfaces.iter().find(|i| i.module == "a").unwrap();
    assert_eq!(a.uses, vec!["b".to_string()]);
    let b = o.interfaces.iter().find(|i| i.module == "b").unwrap();
    assert!(b.uses.is_empty());
}

#[test]
fn effect_facts() {
    let o = ok("fn p() uses io { println(); }\nfn q() uses io {}\nfn r() { }\nfn main() uses io { p(); r(); }");
    let per: Vec<(String, Vec<Effect>, Vec<Effect>)> =
        o.effects.per_fn.iter().map(|f| (f.name.to_string(), f.declared.clone(), f.charged.clone())).collect();
    assert_eq!(
        per,
        vec![
            ("main::p".into(), vec![Effect::Io], vec![Effect::Io]),
            ("main::q".into(), vec![Effect::Io], vec![]),
            ("main::r".into(), vec![], vec![]),
            ("main::main".into(), vec![Effect::Io], vec![Effect::Io]),
        ]
    );
    assert_eq!(o.effects.used, vec![Effect::Io]);
    assert_eq!(o.effects.reachable, vec![Effect::Io]);
    let o = ok("fn q() uses io {}\nfn main() {}");
    assert_eq!(o.effects.used, vec![Effect::Io]);
    assert!(o.effects.reachable.is_empty());
}

#[test]
fn determinism_of_canonical_core() {
    let src = "type Pct = u8 where self <= 100;\nconst C: Pct = 5;\nfn f(x: Pct) -> u8 requires x > 0 ensures result == x { let y = x; y }\nfn main() uses io { let z = f(C); print_uint(z as u64); }";
    let a = ok(src).program.to_canonical_json().unwrap();
    let b = ok(src).program.to_canonical_json().unwrap();
    assert_eq!(a, b);
}

#[test]
fn byte_strings_and_optional_copy_values_in_all_expression_modes() {
    let source = r#"
        #[derive(Copy)]
        struct Tag { bytes: [u8; 5] }
        const BYTES: [u8; 5] = b"λ\0\xff!";
        const TAG: Option<Tag> = Some(Tag { bytes: BYTES });
        fn tag(found: bool) -> Option<Tag>
            ensures result == (if found { Some(Tag { bytes: b"λ\0\xff!" }) } else { None })
        {
            if found { TAG } else { None }
        }
        fn main() -> u8 {
            let empty = b"";
            let nested: Option<Option<[u8; 0]>> = Some(Some(empty));
            let hit = tag(true);
            let miss = tag(false);
            let actual = match hit { Some(t) => t.bytes, None => [0u8; 5] };
            if actual == [0xCEu8, 0xBB, 0, 255, 33] && miss == None && nested == Some(Some(b"")) { 0 } else { 1 }
        }
    "#;
    let program = ok(source).program;
    let entry = makoto_interp::Interpreter::new(&program).unwrap().run_entry(&mut Vec::new()).unwrap();
    assert!(entry.run.contracts_ok());
    assert_eq!(entry.exit_status, Some(0));
}

#[test]
fn optional_payloads_require_executable_copy_values() {
    use makoto_front::codes::BAD_TYPE_POSITION;
    rejects("struct Owned { x: u8 } fn f(x: Owned) -> Option<Owned> { Some(x) } fn main() {}", BAD_TYPE_POSITION);
    rejects("spec fn bad(x: int) -> Option<int> { Some(x) } fn main() {}", BAD_TYPE_POSITION);
}
