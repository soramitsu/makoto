//! [0.2] Struct invariants are represented by a refinement of a private Core
//! struct (ch. 02 §11.4). The refined root must survive places and loans.
use crate::{check_linked_package_as, codes, FrontOutput, LanguageProfile, Options};
use makoto_core::{ClauseOrigin, Rvalue, StmtKind, Ty, TypeDef};
use makoto_interp::Interpreter;

fn check(source: &str) -> Result<FrontOutput, makoto_base::Diagnostics> {
    let opts = Options { package: "limits".into(), ..Options::default() };
    check_linked_package_as(LanguageProfile::V0_2, &[("src/main.mkt", source.as_bytes())], &opts, &[])
}

const RANGE: &str = "struct Range { lo: u64, hi: u64 } invariant |r| r.lo <= r.hi";

#[test]
fn s2_09_writes_keep_the_refined_root_and_constructor_owes_the_predicate() {
    let out = check(&format!(
        "{RANGE}
fn reset(r: &mut Range)
    requires r.hi < u64::MAX
{{
    r.lo = r.hi + 1;
    r.lo = r.hi;
}}
fn main() {{
    let mut r = Range {{ lo: 1, hi: 5 }};
    reset(&mut r);
}}"
    ))
    .unwrap();
    let p = &out.program;
    let TypeDef::Refine(range) = &p.types[1] else { panic!() };
    assert_eq!(range.name.name, "Range");
    assert!(matches!(range.base, Ty::Struct(_)));
    let reset = &p.fns[5];
    assert_eq!(reset.requires[0].origin, ClauseOrigin::Refinement);
    assert_eq!(reset.ensures[0].origin, ClauseOrigin::Refinement);
    let stores: Vec<_> = reset
        .body
        .as_ref()
        .unwrap()
        .iter()
        .filter_map(|s| match &s.kind {
            StmtKind::Assign { place, .. } => Some(place),
            _ => None,
        })
        .collect();
    assert_eq!(stores.len(), 2);
    for place in stores {
        assert!(matches!(reset.locals[place.local.index()].ty, Ty::Refined(_)));
        assert_eq!(place.proj.len(), 1);
    }
    let main = p.func(p.entry.unwrap());
    assert!(main.body.as_ref().unwrap().iter().any(|s| matches!(s.kind, StmtKind::Let { rv: Rvalue::Coerce(_), .. })));
}

#[test]
fn invariant_checked_at_construction_and_at_compile_time_for_constants() {
    for (lo, ok) in [(5, true), (6, false)] {
        let value = format!("Range {{ lo: {lo}, hi: 5 }}");
        let out = check(&format!("{RANGE} fn main() {{ let r = {value}; }}")).unwrap();
        let interp = Interpreter::new(&out.program).unwrap();
        let entry = interp.run_entry(&mut Vec::new()).unwrap();
        assert_eq!(entry.run.contracts_ok(), ok);
        let constant = check(&format!("{RANGE} const R: Range = {value}; fn main() {{ let r = R; }}"));
        if ok {
            let p = constant.unwrap().program;
            let interp = Interpreter::new(&p).unwrap();
            assert!(interp.check_constants().unwrap().ok());
        } else {
            let d = constant.unwrap_err();
            assert!(d.iter().any(|e| e.code == codes::CONST_REFINEMENT), "{d:?}");
        }
    }
}

#[test]
fn invariant_binder_and_visibility_are_checked() {
    for (source, code) in [
        ("struct R { pub n: u64 } invariant |r| r.n < 5", codes::PRIVATE_FIELD),
        ("struct R { n: u64 } invariant |r| r.unknown < 5", codes::UNKNOWN_MEMBER),
        ("struct R { n: u64 } invariant |r| r.n", codes::TYPE_MISMATCH),
        ("struct R { n: R } invariant |r| true", codes::UNBOXED_RECURSIVE_TYPE),
    ] {
        let d = check(&format!("{source} fn main() {{}}")).unwrap_err();
        assert!(d.iter().any(|e| e.code == code), "{source} {d:?}");
    }
}

#[test]
fn copied_fee_components_and_array_projections_preserve_invariants() {
    let out = check(
        "
#[derive(Copy)]
struct Tier { from: u64 }
#[derive(Copy)]
struct Schedule { tiers: [Tier; 2] } invariant |s| s.tiers[0].from < s.tiers[1].from
#[derive(Copy)]
struct Charge { scheduled: u128, paid: u128, waived: u128 } invariant |c| c.scheduled == c.paid + c.waived
fn charge(s: &Schedule) -> Charge {
    let due = s.tiers[1].from as u128;
    Charge { scheduled: due, paid: due - 1, waived: 1 }
}
fn main() -> u8 {
    let s = Schedule { tiers: [Tier { from: 0 }, Tier { from: 5 }] };
    let c = charge(&s);
    if c.paid == 4 { 0 } else { 1 }
}",
    )
    .unwrap();
    let interp = Interpreter::new(&out.program).unwrap();
    let entry = interp.run_entry(&mut Vec::new()).unwrap();
    assert_eq!(entry.exit_status, Some(0));
    assert!(entry.run.contracts_ok(), "{entry:?}");
}

#[test]
fn an_invariant_has_one_source_declaration_and_no_external_field_access() {
    let module = "pub struct Range { lo: u64, hi: u64 } invariant |r| r.lo <= r.hi
        pub fn min(r: &Range) -> u64 { r.lo }
        pub fn range() -> Range { Range { lo: 1, hi: 2 } }";
    let package = |caller: &str| {
        let main = format!("mod intervals; use intervals::Range; use intervals::range; use intervals::min; fn main() {{ {caller} }}");
        let options = Options { package: "limits".into(), ..Options::default() };
        check_linked_package_as(LanguageProfile::V0_2, &[("src/main.mkt", main.as_bytes()), ("src/intervals.mkt", module.as_bytes())], &options, &[])
    };
    let out = package("let r: Range = range(); let n = min(&r);").unwrap();
    let items = &out.references.items;
    assert_eq!(items.iter().filter(|i| i.kind == crate::refs::ItemKind::Struct).count(), 1);
    assert!(out.references.references.iter().any(|r| items[r.target].name.to_string() == "intervals::Range"));
    for caller in ["let r = Range { lo: 1, hi: 2 };", "let r = range(); let x = r.lo;", "let mut r = range(); r.hi = 3;"] {
        let d = package(caller).unwrap_err();
        assert!(d.iter().any(|e| e.code == codes::PRIVATE_FIELD), "{d:?}");
    }
}

#[test]
fn invariant_fields_project_in_constant_initializers_and_respect_copy() {
    let out = check(&format!(
        "{RANGE} const X: Range = Range {{ lo: 4, hi: 5 }};
        const LO: u64 = X.lo;
        fn main() -> u8 {{ if LO == 4 {{ 0 }} else {{ 1 }} }}"
    ))
    .unwrap();
    let interp = Interpreter::new(&out.program).unwrap();
    assert!(interp.check_constants().unwrap().ok());
    assert_eq!(interp.run_entry(&mut Vec::new()).unwrap().exit_status, Some(0));
    let source = format!("{RANGE} fn main() {{ let a = [Range {{ lo: 0, hi: 2 }}; 2]; }}");
    let d = check(&source).unwrap_err();
    assert!(d.iter().any(|e| e.code == codes::BAD_TYPE_POSITION), "{d:?}");
    check(&format!("#[derive(Copy)] {source}")).unwrap();
}

#[track_caller]
fn reject_loan(source: &str) {
    let d = check(source).expect_err("accepted a mutable component without a specified new value");
    assert!(d.iter().any(|e| e.code == codes::COMPONENT_POSTCONDITION), "{source} {d:?}");
}

#[test]
fn component_loans_need_the_final_value_even_under_nested_projections() {
    for loan in [
        "fn use_it(r: &mut Range) { change(&mut r.lo); }",
        "struct Container { item: Range } fn use_it(c: &mut Container) { change(&mut c.item.lo); }",
        "fn use_it(a: &mut [Range]) { change(&mut a[0].hi); }",
        "fn use_it(a: &mut Option<Range>) { if let Some(r) = a { change(&mut r.lo); } }",
        "enum Wrap { Item(Range), Empty } fn use_it(a: &mut Wrap) { if let Wrap::Item(r) = a { change(&mut r.lo); } }",
        "fn use_it(p: &mut Box<Range>) { change(&mut (*p).hi); }",
    ] {
        reject_loan(&format!("{RANGE} fn change(x: &mut u64) {{ x = 5; }} {loan} fn main() {{}}"));
        check(&format!("{RANGE} fn change(x: &mut u64) ensures x == 5 {{ x = 5; }} {loan} fn main() {{}}")).unwrap();
    }
}

#[test]
fn unrelated_weak_partial_and_circular_postconditions_do_not_supply_a_value() {
    for clause in [
        "ensures true",
        "ensures old(x) == 0",
        "ensures y == 0",
        "ensures x <= 5",
        "ensures x == x",
        "ensures x == old(x) + x",
        "ensures x == y && y == x",
        "ensures x == 1 || x == 2",
        "ensures b ==> x == 1",
        "ensures if b { x == 1 } else { true }",
        "ensures if x == 1 { x == 1 } else { x == 2 }",
    ] {
        reject_loan(&format!(
            "{RANGE}
fn change(ghost b: bool, x: &mut u64, y: &mut u64) {clause} {{ x = 1; y = 0; }}
fn use_it(r: &mut Range) {{ let mut other: u64 = 0; change(true, &mut r.lo, &mut other); }}
fn main() {{}}"
        ));
    }
    // An automatically expanded refinement is not an explicit postcondition, even when the
    // refinement itself forces a single value.
    reject_loan(
        "type Zero = u64 where self == 0;
struct S { x: Zero } invariant |s| s.x == 0
fn keep(x: &mut Zero) {}
fn use_it(s: &mut S) { keep(&mut s.x); }
fn main() {}",
    );
}

#[test]
fn contracted_component_loans_work_after_monomorphisation_and_retain_their_place() {
    let out = check(&format!(
        "{RANGE}
fn keep<T>(x: &mut T) ensures x == old(x) {{}}
fn pair(ghost keep_old: bool, x: &mut u64, y: &mut u64)
    ensures x == y && old(y) == y
{{ x = y; }}
fn set(x: &mut u64, b: bool)
    ensures if b {{ x == 1 }} else {{ 0 == x }}
{{ if b {{ x = 1; }} else {{ x = 0; }} }}
fn main() -> u8 {{
    let mut r = Range {{ lo: 1, hi: 5 }};
    keep(&mut r.lo);
    pair(true, &mut r.lo, &mut r.hi);
    set(&mut r.lo, false);
    if r.lo == 0 && r.hi == 5 {{ 0 }} else {{ 1 }}
}}"
    ))
    .unwrap();
    let f = out.program.func(out.program.entry.unwrap());
    let mut components = 0;
    for s in f.body.as_ref().unwrap() {
        if let StmtKind::Call { args, .. } = &s.kind {
            for arg in args {
                if let makoto_core::Arg::Mut(place) = arg {
                    assert!(matches!(f.locals[place.local.index()].ty, Ty::Refined(_)));
                    assert_eq!(place.proj.len(), 1);
                    components += 1;
                }
            }
        }
    }
    assert_eq!(components, 4);
    let entry = Interpreter::new(&out.program).unwrap().run_entry(&mut Vec::new()).unwrap();
    assert_eq!(entry.exit_status, Some(0));
    assert!(entry.run.contracts_ok(), "{entry:?}");
}

#[test]
fn slice_loans_need_the_full_view_and_shared_or_whole_loans_are_unchanged() {
    let array = "struct Data { a: [u64; 2] } invariant |d| d.a[0] <= d.a[1]
fn use_it(d: &mut Data) { keep(&mut d.a[0..1]); }
fn main() {}";
    reject_loan(&format!("{array} fn keep(x: &mut [u64]) ensures x.len() == old(x).len() {{}}"));
    check(&format!("{array} fn keep(x: &mut [u64]) ensures x@ == old(x)@ {{}}")).unwrap();
    check(&format!(
        "{RANGE}
fn shared(x: &u64) {{}}
fn whole(x: &mut Range) {{}}
struct Plain {{ n: u64 }}
fn ordinary(x: &mut u64) {{}}
fn use_it(a: &mut [Range], p: &mut Plain) {{
    shared(&a[0].lo);
    whole(&mut a[0]);
    ordinary(&mut p.n);
}}
fn main() {{}}"
    ))
    .unwrap();
}

#[test]
fn predicates_call_spec_functions_and_quantify_over_dependent_ranges() {
    let source = "
spec fn within(x: u8) -> bool { x < 10 }
type Digit = u8 where within(self);
struct Digits { data: [u8; 2] } invariant |d|
    forall |i in 0..2, j in i..2| within(d.data[j])
fn set(d: &mut Digits, x: Digit) { d.data[1] = x; }
fn main() {
    let mut d = Digits { data: [0, 2] };
    set(&mut d, 9);
}";
    for (program, ok) in [
        (source.to_owned(), true),
        (source.replace("[0, 2]", "[10, 2]"), false),
        (source.replace("set(&mut d, 9)", "set(&mut d, 10)"), false),
        (source.replace("d.data[1] = x", "d.data[1] = 10"), false),
    ] {
        let out = check(&program).unwrap_or_else(|d| panic!("{d:?}"));
        let entry = Interpreter::new(&out.program).unwrap().run_entry(&mut Vec::new()).unwrap();
        assert!(entry.run.unknown.is_empty(), "{entry:?}");
        assert_eq!(entry.run.contracts_ok(), ok, "{program} {entry:?}");
    }
}

#[test]
fn predicates_are_closed_and_constants_still_require_decidable_checks() {
    for (declaration, code) in [
        ("type A = u8 where forall |i: int| i == i;", codes::BAD_REFINEMENT),
        ("struct S { x: u8 } invariant |s| exists |i in 0..2, j: int| i == j", codes::BAD_REFINEMENT),
        ("type A = u8 where old(self) == self;", codes::BAD_OLD),
        ("fn exec(x: u8) -> bool { true } type A = u8 where exec(self);", codes::EXEC_IN_SPEC),
        ("type A = u8 where positive(self); const N: A = 2;", codes::CONST_REFINEMENT),
        ("struct S { n: u8 } invariant |s| positive(s.n) const N: S = S { n: 2 };", codes::CONST_REFINEMENT),
        ("type A = u8 where exists |i in 0..2| i == self; const N: A = 1;", codes::CONST_REFINEMENT),
    ] {
        let d = check(&format!("spec fn positive(x: u8) -> bool {{ x > 0 }} {declaration} fn main() {{}}")).unwrap_err();
        assert!(d.iter().any(|e| e.code == code), "{declaration} {d:?}");
    }
}

#[test]
fn implicit_recursion_through_a_predicate_has_a_source_diagnostic() {
    for declarations in [
        "spec fn positive(x: A) -> bool { x > 0 }",
        "spec fn positive(x: u8) -> bool { helper(x) } spec fn helper(x: A) -> bool { true }",
        "spec fn positive(x: A) -> bool decreases x { if x == 0 { false } else { positive(x) } }",
    ] {
        let d = check(&format!("type A = u8 where positive(self); {declarations} fn main() {{}}")).unwrap_err();
        assert!(d.iter().any(|e| e.code == codes::BAD_SPEC_RECURSION), "{d:?}");
        assert!(!d.iter().any(|e| e.code == codes::INTERNAL), "{d:?}");
    }
}

#[test]
fn checking_a_constructor_in_a_predicate_must_terminate() {
    let direct = "struct R { x: u8 } invariant |r| (R { x: r.x }).x == r.x";
    let indirect = "struct R { x: u8 } invariant |r| (S { x: r.x }).x == r.x
                    struct S { x: u8 } invariant |s| (R { x: s.x }).x == s.x";
    for source in [direct, indirect] {
        for (init, code) in [("", codes::TYPE_CYCLE), ("const N: R = R { x: 3 };", codes::CONST_REFINEMENT)] {
            let d = check(&format!("{source} {init} fn main() {{}}")).unwrap_err();
            assert!(d.iter().any(|e| e.code == code), "{source} {init} {d:?}");
            assert!(!d.iter().any(|e| e.code == codes::INTERNAL), "{d:?}");
        }
    }
    // Two sibling coercions may use the same predicate independently.
    check("struct S { x: u8 } invariant |s| s.x < 10
           struct R { x: u8 } invariant |r| (S { x: r.x }).x == (S { x: r.x }).x
           const N: R = R { x: 3 };
           fn main() {}").unwrap();
}
