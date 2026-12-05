mod common;

use common::{ok, ok_files};
use makoto_core::{IntTy, LocalOrigin, ParamMode, QName, Ty};
use makoto_front::{
    surface::{compare, Comparison, Data, Subject},
    FrontOutput,
};
use std::collections::BTreeMap;

fn owners(out: &FrontOutput) -> BTreeMap<String, String> {
    out.surface.modules.iter().map(|s| (s.clone(), "pkg".into())).collect()
}

fn pair(a: &FrontOutput, b: &FrontOutput) -> Comparison {
    compare(&a.surface, &owners(a), &b.surface, &owners(b)).unwrap()
}

fn with_main(src: &str) -> FrontOutput {
    ok(&format!("{src}\nfn main() {{}}"))
}

fn check_clean(c: &Comparison) {
    assert!(c.breaks.is_empty(), "{:?}", c.breaks);
    assert!(c.unknown.is_empty(), "{:?}", c.unknown);
}

fn expect_rule(a: &str, b: &str, rule: &str) {
    let old = with_main(a);
    check_clean(&pair(&old, &old));
    let change = pair(&old, &with_main(b));
    assert!(change.breaks.iter().any(|f| f.rule == rule), "expected {rule} for {a} => {b}: {change:#?}");
}

#[test]
fn unused_exports_access_copy_construction_and_enum_membership() {
    for (old, new, rule) in [
        ("pub const UNUSED: u8 = 3;", "", "removed"),
        ("pub fn unused() {}", "fn unused() {}", "public"),
        ("pub const Old: u8 = 3;", "pub fn Old() {}", "kind"),
        ("pub struct T { pub x: u8 }", "pub struct T { x: u8 }", "field-access/x"),
        ("pub struct T { pub x: u8 }", "pub struct T { pub x: u8, pub y: bool }", "constructor"),
        ("pub struct T { pub x: u8 }", "pub struct T { pub x: u16 }", "field-type/x"),
        ("#[derive(Copy)] pub struct T { pub x: u8 }", "pub struct T { pub x: u8 }", "copy"),
        ("pub enum E { One, Two }", "pub enum E { One, Two, Three }", "variants"),
        ("pub enum E { One, Two }", "pub enum E { One }", "variants"),
        ("pub type A = u16;", "pub type A = u8;", "alias-target"),
        ("pub type R = u8 where true;", "pub type R = u16 where true;", "refinement-base"),
    ] {
        expect_rule(old, new, rule);
    }
    let hidden = with_main("pub struct S { n: u8 }");
    let visible = with_main("#[derive(Copy)] pub struct S { pub n: u8 }");
    check_clean(&pair(&hidden, &visible));
    let changed = with_main("pub struct S { n: bool }");
    let layout = pair(&hidden, &changed);
    assert!(layout.breaks.is_empty());
    assert_eq!(layout.unknown[0].finding.rule, "representation");
}

#[test]
fn positional_signatures_effects_and_the_shared_array_exception() {
    for (old, new, rule) in [
        ("pub fn f(x: &u8) {}", "pub fn f(x: &mut u8) {}", "parameter-mode/0"),
        ("pub fn f(x: u8) {}", "pub fn f(ghost x: u8) {}", "parameter-mode/0"),
        ("pub fn f(x: u8) {}", "pub fn f() {}", "arity"),
        ("pub fn f(x: u8,y: bool) {}", "pub fn f(y: bool,x: u8) {}", "parameter-type/0"),
        ("pub fn f() -> u8 { 0 }", "pub fn f() -> u16 { 0 }", "result-type"),
        ("pub fn f() {}", "pub fn f() uses io {}", "effects"),
    ] {
        expect_rule(old, new, rule);
    }
    let old = with_main("pub fn f(x: &[u8; 3]) {}");
    let new = with_main("pub fn f(x: &[u8]) {}");
    let c = pair(&old, &new);
    assert!(c.breaks.is_empty());
    assert_eq!(c.unknown.len(), 1);
    assert_eq!(c.unknown[0].finding.rule, "parameter-type/0");
    let u16s = with_main("pub fn f(x: &[u16]) {}");
    assert_eq!(pair(&old, &u16s).breaks[0].rule, "parameter-type/0");
}

#[test]
fn refinement_only_changes_are_unknown_in_every_source_type_position() {
    let types = "type R = u8 where self < 4; type S = u8 where self < 8; type T = R where self > 0;";
    for (old, new, rule) in [
        ("pub fn f(x: T) {}", "pub fn f(x: S) {}", "parameter-type/0"),
        ("pub fn f(x: &mut R) {}", "pub fn f(x: &mut S) {}", "parameter-type/0"),
        ("pub fn f(x: &mut [T; 2]) {}", "pub fn f(x: &mut [S; 2]) {}", "parameter-type/0"),
        ("pub fn f() -> T { 1 }", "pub fn f() -> u8 { 1 }", "result-type"),
        ("pub struct F { pub f: [T; 2] }", "pub struct F { pub f: [S; 2] }", "field-type/f"),
        ("pub type A = T;", "pub type A = S;", "alias-target"),
        ("pub type B = T where true;", "pub type B = S where true;", "refinement-base"),
    ] {
        let old = with_main(&format!("{types} {old}"));
        let new = with_main(&format!("{types} {new}"));
        for c in [pair(&old, &new), pair(&new, &old)] {
            assert!(c.breaks.is_empty(), "{rule}: {c:#?}");
            assert!(c.unknown.iter().any(|u| u.finding.rule == rule && u.reason.contains("refinement")), "{rule}: {c:#?}");
        }
    }
    let old = with_main(&format!("{types} pub fn f(x: R, y: S) {{}}"));
    let new = with_main(&format!("{types} pub fn f(x: S, y: R) {{}}"));
    for c in [pair(&old, &new), pair(&new, &old)] {
        assert!(c.breaks.is_empty(), "{c:#?}");
        assert_eq!(c.unknown.len(), 2);
    }
}

#[test]
fn distinct_erased_carriers_and_nominal_structs_remain_breaks() {
    let types = "pub struct P { pub v: u8 } pub struct Q { pub v: u8 }
        type R = u8 where true; type S = u16 where true;";
    for (left, right) in [("P", "Q"), ("R", "S")] {
        let build = |ty| with_main(&format!("{types} pub fn f(x: {ty}) {{}}"));
        for c in [pair(&build(left), &build(right)), pair(&build(right), &build(left))] {
            assert!(c.breaks.iter().any(|f| f.rule == "parameter-type/0"), "{c:#?}");
        }
    }
}

#[test]
fn a_changed_result_annotation_does_not_compare_an_unrelated_private_declaration() {
    let old = with_main("type R = u8 where self < 5; pub fn get() -> R { 1 }");
    for ty in ["u8", "u16"] {
        // The new export has no OLD clients. Its R no longer describes a result of get.
        let new = with_main(&format!("type R = {ty} where self < 10; type S = u8 where self < 5;
            pub fn get() -> S {{ 1 }} pub fn new_route() -> R {{ 2 }}"));
        let c = pair(&old, &new);
        assert!(c.breaks.is_empty(), "{c:#?}");
        assert!(c.unknown.iter().any(|e| e.finding.rule == "result-type"));
        assert!(!c.entries.iter().any(|e| e.key.2 == "R"));
    }
}

#[test]
fn complete_constant_values_distinguish_public_and_hidden_projections() {
    let src = "pub struct S { pub v: u8, h: u8 } pub const C: S = S { v: 1, h: 2 };";
    let old = with_main(src);
    let hidden = pair(&old, &with_main(&src.replace("h: 2", "h: 3")));
    assert!(hidden.breaks.is_empty());
    assert_eq!(hidden.unknown[0].finding.rule, "constant-value");
    let visible = pair(&old, &with_main(&src.replace("v: 1", "v: 2")));
    assert!(visible.unknown.is_empty());
    assert_eq!(visible.breaks[0].rule, "constant-value");
    let unchanged = pair(&old, &with_main(&src.replace("h: 2", "h: 1 + 1")));
    check_clean(&unchanged);
    expect_rule("pub const C: u16 = 2;", "pub const C: u8 = 2;", "constant-type");
}

#[test]
fn constant_uses_erase_refinements_of_scalars_arrays_and_options() {
    let src = "pub type R = u8 where self < 5; pub type Small = R where self > 0;
        pub const C: R = 3; pub const A: [Small; 2] = [1, 2]; pub const O: Option<Small> = Some(3);";
    let client = "mod m; fn main() {
        let mut x = m::C; x = 200; let y: u8 = m::C; let z: m::R = m::C;
        let mut a = m::A; a = [200, 201]; let b: [m::R; 2] = m::A;
        let mut o = m::O; o = Some(200); let p: Option<m::R> = m::O;
    }";
    let build = |defs: &str| ok_files(&[("src/m.mkt", defs), ("src/main.mkt", client)]);
    let old = build(src);
    let new = build(&src.replace("C: R", "C: u8").replace("[Small;", "[u8;").replace("Option<Small>", "Option<u8>"));
    for side in [&old, &new] {
        let main = side.program.func(side.program.entry.unwrap());
        let byte = Ty::Int(IntTy::U8);
        for (binding, expected) in [("x", byte.clone()), ("a", Ty::Array(Box::new(byte.clone()), 2)), ("o", Ty::Option(Box::new(byte)))] {
            let local = main.locals.iter().find(|l| matches!(&l.origin, LocalOrigin::Source { name, .. } if name == binding)).unwrap();
            assert_eq!(local.ty, expected);
        }
    }
    for c in [pair(&old, &new), pair(&new, &old)] {
        check_clean(&c);
    }
}

#[test]
fn only_observable_constant_types_expose_invariant_membership() {
    let src = "type R = u8 where self < 5; type Array = [R; N]; const N: usize = 2; const M: usize = 2;
        pub const C: R = 1; pub const A: Array = [1, 2]; pub const O: Option<R> = Some(1);
        struct Hidden { x: R } pub const H: Hidden = Hidden { x: 1 };
        enum E { A, B } type Part = E where true; pub const V: Part = E::A;";
    let old = with_main(src);
    let new = with_main(&src.replace("< 5", "< 4").replace("A, B", "B, A"));
    for c in [pair(&old, &new), pair(&new, &old)] {
        check_clean(&c);
        assert!(!c.entries.iter().any(|e| matches!(e.key.2.as_str(), "R" | "Part")));
        assert!(c.entries.iter().any(|e| e.key.2 == "Hidden" && !e.skipped));
        assert!(c.entries.iter().any(|e| e.key.2 == "E" && matches!(e.old, Subject::Type(Ty::Enum(_)))));
        for e in c.entries.iter().filter(|e| matches!(e.key.2.as_str(), "A" | "O")) {
            assert!(matches!(&e.old, Subject::Type(Ty::Array(t, _) | Ty::Option(t)) if matches!(**t, Ty::Int(_))));
            assert!(e.skipped);
        }
    }
    let rebound = with_main(&src.replace("N: usize = 2", "N: usize = M"));
    let c = pair(&old, &rebound);
    assert!(c.entries.iter().any(|e| e.key.2 == "A" && e.slot.as_deref() == Some("constant") && !e.skipped));
}

#[test]
fn source_accessibility_changes_independently_of_visibility() {
    let base = "pub fn f() {} fn main() {}";
    let old = ok_files(&[("src/main.mkt", base), ("src/main.spec.mkt", "pub fn f();")]);
    let new = ok(base);
    assert_eq!(pair(&old, &new).breaks[0].rule, "spec-file-access");
    check_clean(&pair(&new, &old));
}

#[test]
fn normalized_field_variant_binder_and_parameter_order_ignores_spelling() {
    let src = "pub enum E { A, B }
        #[derive(Copy)] pub struct S { pub n: u8, pub e: E }
        pub const C: S = S { n: 2, e: E::B };
        pub spec fn is_b(val: S) -> bool {
            val.n == C.n && match val.e { E::A => false, E::B => true }
        }
        pub spec fn positive(a: Seq<u8>) -> bool { forall |i in 0..a.len()| a[i] > 0 }
        type A = u8; pub type B = A;
        pub fn run(val: B) ensures val == old(val) {}";
    let old = with_main(src);
    let new_src = src
        .replace("A, B", "B, A")
        .replace("pub n: u8, pub e: E", "pub e: E, pub n: u8")
        .replace("val", "input")
        .replace("|i in", "|k in")
        .replace("a[i]", "a[k]");
    let c = pair(&old, &with_main(&new_src));
    check_clean(&c);
    assert!(c.entries.iter().all(|e| e.skipped), "{c:?}");
    let alias = pair(&old, &with_main(&src.replace("pub type B = A", "pub type B = u8")));
    check_clean(&alias);
}

#[test]
fn closure_follows_foreign_private_helpers_and_erased_constants_but_excludes_exec_bodies() {
    let build = |body: &str, other: &str| {
        ok_files(&[
            ("src/main.mkt", "mod a; mod b; pub fn run() ensures a::rate(1) > 0 {} fn main() {}"),
            ("src/a.mkt", ""),
            ("src/a.spec.mkt", "pub spec fn rate(x: int) -> int { b::f(x) }"),
            ("src/b.mkt", other),
            ("src/b.spec.mkt", body),
        ])
    };
    let src = "const K: u8 = 1; spec fn helper(x: int) -> int { x + K } pub spec fn f(x: int) -> int { helper(x) }";
    let old = build(src, "pub fn side() { let z = K; }");
    let changed = build(&src.replace("u8 = 1", "u8 = 2"), "pub fn side() { let z = K; }");
    let mut packages = owners(&old);
    packages.insert("b".into(), "dependency".into());
    let compare_owners = |new: &FrontOutput| compare(&old.surface, &packages, &new.surface, &packages).unwrap();
    assert!(compare_owners(&old).entries.iter().all(|e| e.skipped));
    let c = compare_owners(&changed);
    check_clean(&c);
    for name in ["rate", "run", "f"] {
        assert!(!c.entries.iter().find(|e| e.key.2 == name).unwrap().skipped);
    }
    assert!(c.entries.iter().find(|e| e.key.2 == "side").unwrap().skipped);
    let changed = build(&src.replace("x + K", "x - K"), "pub fn side() { let z = K; }");
    let c = compare_owners(&changed);
    let rate = c.entries.iter().find(|e| e.key.2 == "rate").unwrap();
    assert_eq!(rate.key.0, "pkg");
    assert!(!rate.skipped && Some(rate.old_digest) != rate.new_digest);
    assert!(c.entries.iter().any(|e| e.key.2 == "f" && e.key.0 == "dependency" && !e.skipped));
    assert!(c.entries.iter().find(|e| e.key.2 == "side").unwrap().skipped);
    let body_only = build(src, "pub fn side() {}");
    assert!(compare_owners(&body_only).entries.iter().all(|e| e.skipped));
}

#[test]
fn type_correspondence_roots_and_source_parameter_modes() {
    let src = "type V = u8 where self < 5; type M = u8 where self < 5;
        pub type P = u8 where self < 5; pub struct S { pub m: M }
        pub fn apply(a: V,b: &V,c: &mut M,ghost d: V) -> M { a }";
    let old = with_main(src);
    let new = with_main(&src.replace("< 5", "< 6"));
    let c = pair(&old, &new);
    check_clean(&c);
    for name in ["P", "M", "S", "apply"] {
        let entry = c.entries.iter().find(|e| e.key.2 == name).unwrap();
        assert!(!entry.skipped);
    }
    assert!(!c.entries.iter().any(|e| e.key.2 == "V"));
    let Data::Callable(f) = &old.surface.declarations[&QName::new("main", "apply")].data else { panic!() };
    assert_eq!(f.params.iter().map(|a| a.0).collect::<Vec<_>>(), [ParamMode::Value, ParamMode::Ref, ParamMode::RefMut, ParamMode::Ghost]);
    assert!(matches!(f.result, Ty::Refined(_)));
    assert!(!f.ensures.is_empty());
}

#[test]
fn sealed_example_targets_and_test_classification() {
    let source = "pub fn pick() -> u8 { 1 } fn hidden() -> u8 { 0 } fn main() {}";
    let spec = "pub fn pick() -> u8 ensures result == 1; fn hidden() -> u8;
        example pick() == 1; example pick() != 0; example hidden() == 0;";
    let old = ok_files(&[("src/main.mkt", source), ("src/main.spec.mkt", spec)]);
    let deleted =
        ok_files(&[("src/main.mkt", source), ("src/main.spec.mkt", "pub fn pick() -> u8 ensures result == 1; fn hidden() -> u8;")]);
    let c = pair(&old, &deleted);
    check_clean(&c);
    assert_eq!(old.surface.declarations.values().filter(|d| matches!(d.data, Data::Example { .. })).count(), 3);
    let replay: Vec<_> = c.entries.iter().filter(|e| matches!(e.old, Subject::Example(_))).collect();
    assert_eq!(replay.len(), 2);
    assert!(replay.iter().all(|e| e.new_digest.is_none() && !e.skipped && matches!(e.new, Some(Subject::Function(_)))));
    let old = with_main("pub fn t() {}");
    let new = with_main("#[test] pub fn t() {}");
    let Data::Callable(c) = &new.surface.declarations[&QName::new("main", "t")].data else { panic!() };
    assert!(c.test);
    assert!(!pair(&old, &new).entries.iter().find(|e| e.key.2 == "t").unwrap().skipped);
}

#[test]
fn modules_owners_and_additions_are_sorted_and_complete() {
    let old = ok("fn main() {}");
    let new = ok_files(&[("src/main.mkt", "mod empty; pub fn added() {} fn main() {}"), ("src/empty.mkt", "")]);
    let c = pair(&old, &new);
    check_clean(&c);
    assert_eq!(c.added_modules, vec![("pkg".into(), "empty".into())]);
    assert_eq!(c.added_exports[0].2, "added");
    let removed = pair(&new, &old);
    assert!(removed.breaks.iter().any(|f| f.rule == "module"));
    assert!(removed.breaks.iter().any(|f| f.rule == "removed"));
    let mut padded = owners(&old);
    padded.insert("empty".into(), "extra-owner".into());
    assert_eq!(compare(&new.surface, &owners(&new), &old.surface, &padded).unwrap(), removed);
    let moved = BTreeMap::from([("main".into(), "new-owner".into())]);
    assert!(compare(&old.surface, &owners(&old), &old.surface, &moved).unwrap().breaks.iter().any(|f| f.rule == "module"));
    assert!(compare(&old.surface, &BTreeMap::new(), &old.surface, &moved).is_err());
}

#[test]
fn public_alias_to_a_private_struct_exposes_its_literal() {
    let src = "struct Hidden { pub n: u8 } pub type A = Hidden;";
    let old = with_main(src);
    let Data::Struct { constructible, .. } = &old.surface.declarations[&QName::new("main", "Hidden")].data else { panic!() };
    assert!(constructible);
    let c = pair(&old, &with_main(&src.replace("pub n: u8", "pub n: u8, pub m: u8")));
    assert!(c.breaks.iter().any(|f| f.rule == "constructor"));
}

#[test]
fn private_constant_representation_and_anonymous_refinements_are_uncertain() {
    let src = "struct Hidden { h: u8 } pub const C: Hidden = Hidden { h: 1 };";
    let c = pair(&with_main(src), &with_main(&src.replace("Hidden", "Inner")));
    assert!(c.breaks.is_empty(), "{c:?}");
    assert_eq!(c.unknown[0].finding.rule, "constant-type");
    let old = with_main("pub spec fn f(n: nat) -> int { n }");
    let new = with_main("pub spec fn f(n: int) -> int { n }");
    let c = pair(&old, &new);
    assert!(c.breaks.is_empty());
    assert_eq!(c.unknown[0].finding.rule, "parameter-type/0");
}

#[test]
fn example_ordinals_do_not_enter_observation_digests() {
    let src = "pub fn f() -> u8 { 1 } fn main() {}";
    let spec = "pub fn f() -> u8 ensures result == 1; ";
    let old = ok_files(&[("src/main.mkt", src), ("src/main.spec.mkt", &format!("{spec} example f() == 1; example f() != 2;"))]);
    let new = ok_files(&[("src/main.mkt", src), ("src/main.spec.mkt", &format!("{spec} example f() != 2; example f() == 1;"))]);
    let c = pair(&old, &new);
    assert_eq!(c.entries.iter().filter(|e| matches!(e.old, Subject::Example(_))).count(), 2);
    assert!(c.entries.iter().all(|e| e.skipped));
}

#[test]
fn anonymous_aggregate_correspondence_follows_only_observable_routes() {
    let src = "type R = u8 where self < 5;
        pub struct Public { pub arr: [R; 2], secret: [R; 1] }
        pub const C: [R; 2] = [1, 2];
        pub fn touch(x: &mut [R; 2], y: &[R], z: [R; 1]) {}
        pub fn make() -> [R; 1] { [1] }";
    let old = with_main(src);
    let changed = with_main(&src.replace("< 5", "< 6"));
    let c = pair(&old, &changed);
    check_clean(&c);
    let slots: Vec<_> = c.entries.iter().filter_map(|e| e.slot.as_ref().map(|p| (e.key.2.as_str(), p.as_str(), e.skipped))).collect();
    assert_eq!(slots, [("C", "constant", true), ("Public", "field/arr", false), ("make", "result", false), ("touch", "parameter/0", false)]);
    assert!(pair(&old, &old).entries.iter().all(|e| e.skipped));
    // A constant initializer and a different clause are outside their source types.
    let edit = with_main(&src.replace("= [1, 2]", "= [1, 3]").replace("z: [R; 1]) {}", "z: [R; 1]) ensures true {}"));
    let c = pair(&old, &edit);
    assert!(c.entries.iter().filter(|e| e.slot.is_some()).all(|e| e.skipped));
    assert!(c.breaks.iter().any(|f| f.key.2 == "C"));
}

#[test]
fn source_kind_measure_and_positional_order() {
    let proof = |body| ok_files(&[("src/main.mkt", "fn main() {}"), ("src/main.proof.mkt", body)]);
    let lemma = proof("pub lemma p() ensures true {}");
    let axiom = proof("pub axiom p() ensures true;");
    assert_eq!(pair(&lemma, &axiom).breaks[0].rule, "kind");
    let src = "pub spec fn f(x: int) -> int decreases x { if x <= 0 { 0 } else { f(x - 1) } }";
    let c = pair(&with_main(src), &with_main(&src.replace("decreases x", "decreases x + 1")));
    check_clean(&c);
    assert!(!c.entries.iter().find(|e| e.key.2 == "f").unwrap().skipped);
    expect_rule("pub fn f(x: bool,y: u8) {}", "pub fn f(y: u8,x: bool) {}", "parameter-order");
}

#[test]
fn callers_can_project_and_copy_an_inferred_private_result() {
    let src = "#[derive(Copy)] struct Hidden { pub x: u8 } pub fn get() -> Hidden { Hidden { x: 1 } }";
    let bare = "mod m; fn main() {}";
    let project = "mod m; fn main() { let v = m::get(); let x = v.x; }";
    let copy = "mod m; fn main() { let v = m::get(); let w = v; let x = v.x; }";
    let build = |src: &str, client: &str| ok_files(&[("src/m.mkt", src), ("src/main.mkt", client)]);
    let old = build(src, bare);
    for (new, client, rule) in [(src.replace("pub x", "x"), project, "field-access/x"), (src.replace("#[derive(Copy)] ", ""), copy, "copy")]
    {
        build(src, client);
        assert!(common::check_files(&[("src/m.mkt", &new), ("src/main.mkt", client)]).is_err());
        let c = pair(&old, &build(&new, bare));
        assert!(c.breaks.iter().any(|f| f.key.2 == "Hidden" && f.rule == rule), "{c:?}");
        assert!(c.entries.iter().any(|e| e.key.2 == "Hidden" && matches!(e.old, Subject::Type(Ty::Struct(_)))));
    }
}

#[test]
fn inferred_public_fields_and_returned_elements_have_invariant_membership() {
    let src = "type R = u8 where self < 5; type A = u8 where self < 5; type U = u8 where self < 5;
        struct Hidden { pub x: R, pub arr: [R; 1], secret: U }
        pub fn get() -> Hidden { Hidden { x: 1, arr: [1], secret: 1 } }
        pub fn array() -> [A; 1] { [1] }
        pub fn read(only: &[U]) {}";
    let c = pair(&with_main(src), &with_main(&src.replace("< 5", "< 4")));
    check_clean(&c);
    for name in ["R", "A", "Hidden"] {
        assert!(c.entries.iter().any(|e| e.key.2 == name && matches!(e.old, Subject::Type(_)) && !e.skipped));
    }
    assert!(c.entries.iter().any(|e| e.key.2 == "get" && e.slot.as_deref() == Some("result/field/arr") && !e.skipped));
    assert!(!c.entries.iter().any(|e| e.key.2 == "U"));
}

#[test]
fn executable_private_results_have_invariant_membership_in_both_directions() {
    let src = "type R = u8 where self < 5; pub fn get() -> R { 1 }
        type Ghost = u8 where self < 5; pub spec fn read() -> Ghost { 1 }";
    let old = with_main(src);
    let new = with_main(&src.replace("< 5", "< 10"));
    for c in [pair(&old, &new), pair(&new, &old)] {
        check_clean(&c);
        let types: Vec<_> = c.entries.iter().filter(|e| matches!(e.old, Subject::Type(_))).collect();
        assert_eq!(types.len(), 1, "{types:?}");
        assert_eq!((types[0].key.2.as_str(), types[0].slot.as_deref(), types[0].skipped), ("R", None, false));
        assert!(c.entries.iter().all(|e| e.slot.is_none()));
    }
    assert!(pair(&old, &old).entries.iter().all(|e| e.skipped));
}
