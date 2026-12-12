use super::MAX_SIZE;
use crate::term::{app, eq, int, nat, seq_get, seq_len, Bv, Carrier, Term};
use crate::{DefinitionBodies, Goal};
use makoto_front::{check_package, source_map, Options};

fn definitions(src: &str) -> DefinitionBodies {
    let files = [("src/main.mkt", src.as_bytes())];
    let p = check_package(
        &files,
        &Options {
            package: "observations".into(),
            granted: None,
        },
    )
    .unwrap_or_else(|ds| panic!("{}", ds.render(&source_map(&files))))
    .program;
    DefinitionBodies::from_program(&p).unwrap()
}

fn normalized(d: &DefinitionBodies, claim: Term) -> Term {
    let mut g = Goal {
        binders: vec![],
        hyps: vec![],
        claim,
    };
    d.compute(&mut g);
    g.claim
}

fn call(name: &str, args: Vec<Term>) -> Term {
    app(
        Term::SpecFn {
            module: "main".into(),
            name: name.into(),
        },
        args,
    )
}

const RANGES: &str = r#"
spec fn distance(x: int) -> int {
    let magnitude = if x < 0 { -x } else { x };
    if magnitude <= 4 { magnitude } else { 4 }
}
spec fn gap(x: int) -> int {
    if x <= -3 { -x } else if x >= 2 { x } else { 0 }
}
spec fn scale(x: int) -> int { x * 2 }
spec fn buckets(n: int) -> int
    requires n >= 0
    decreases n
{ if n < 4 { 1 } else { 1 + buckets(n / 4) } }
fn main() {}
"#;

#[test]
fn interval_branches_enclose_each_concrete_evaluation_and_reject_overflow() {
    let d = definitions(RANGES);
    for (name, lo, hi, expected) in [
        ("distance", -7, 8, (0, 8)),
        ("distance", -3, -2, (2, 3)),
        ("gap", -5, 3, (0, 5)),
        ("gap", -2, 1, (0, 0)),
        ("buckets", 1, 63, (1, 3)),
        ("buckets", -1, -1, (0, 0)),
    ] {
        assert_eq!(
            d.integer_image("main", name, vec![(lo, hi)]),
            Some(expected),
            "{name} {lo}..={hi}"
        );
        for x in lo..=hi {
            let n = match name {
                "distance" => x.abs().min(4),
                "gap" if (-2..=1).contains(&x) => 0,
                "gap" => x.abs(),
                "buckets" if x < 0 => 0,
                "buckets" if x < 4 => 1,
                "buckets" if x < 16 => 2,
                "buckets" => 3,
                _ => unreachable!(),
            };
            assert!((expected.0..=expected.1).contains(&n));
            assert_eq!(
                normalized(&d, eq(call(name, vec![int(x)]), int(n))),
                Term::True
            );
        }
    }
    assert_eq!(d.integer_image("main", "scale", vec![(0, i128::MAX)]), None);
    assert_eq!(
        d.integer_image("main", "distance", vec![(i128::MIN, -1)]),
        None
    );
}

const READS: &str = r#"
spec fn window(s: Seq<u8>, at: int, n: int) -> bool {
    0 <= at && at + n <= s.len()
        && forall |i in 0..n| s[at + i] == 0
}
spec fn fold(s: Seq<u8>, first: int, last: int) -> int
    requires 0 <= first && first <= last && last <= s.len()
    decreases last - first
{
    if first == last { 0 } else { s[last - 1] as int + fold(s, first, last - 1) }
}
spec fn pairwise(s: Seq<u8>, at: int, n: int) -> bool {
    let last = at + n;
    window(s, at, n) && window(s, last - 1, 2)
}
fn main() {}
"#;

#[test]
fn finite_reads_include_overlap_and_the_domain_but_never_guess_a_dynamic_offset() {
    let d = definitions(READS);
    let s = Bv::new("s").var();
    let footprint =
        |name: &str, at: Term, n| d.list_footprint("main", name, &[s.clone(), at, int(n)], 0);
    let range = footprint("pairwise", int(3), 3).unwrap();
    assert_eq!(range.indices, [3, 4, 5, 6].into());
    assert!(range.element_ranges.is_empty());
    assert!(footprint("window", int(1), 0).unwrap().indices.is_empty());
    assert_eq!(footprint("window", int(1), 32).unwrap().indices.len(), 32);
    assert!(footprint("window", int(1), 33).is_none());
    assert!(footprint("window", Bv::new("unknown").var(), 1).is_none());
    let fold = d.fold_footprint("main", "fold").unwrap();
    assert_eq!((fold.list, fold.start, fold.end), (0, 1, 2));
    assert_eq!(fold.element_ranges, [(0, 255)].into());
    let outside = definitions(&READS.replace("s[last - 1] as int", "s[0] as int"));
    assert!(outside.fold_footprint("main", "fold").is_none());
}

const TYPES: &str = r#"
enum Mode { Empty, Full }
#[derive(Copy)]
struct Cell { mode: Mode, bytes: [u8; 2] }
fn main() {}
"#;

#[test]
fn a_lazy_repeated_sequence_clamps_subranges_and_uses_the_typed_default() {
    let d = definitions(TYPES);
    for n in [2, MAX_SIZE] {
        let list = app(Term::Const("List.replicate"), vec![nat(n), int(19)]);
        for (lo, hi, length) in [(-3, 1, 1), (1, 0, 0), (0, n as i128 + 1, n as i128)] {
            let view = app(
                Term::Const("Makoto.Seq.subrange"),
                vec![list.clone(), int(lo), int(hi)],
            );
            assert_eq!(
                normalized(&d, eq(seq_len(view.clone()), int(length))),
                Term::True
            );
            for (i, expected) in [(-1, 0), (0, if length > 0 { 19 } else { 0 }), (length, 0)] {
                assert_eq!(
                    normalized(&d, eq(seq_get(view.clone(), int(i)), int(expected))),
                    Term::True
                );
            }
        }
    }
    let cell = Carrier::Named {
        module: "main".into(),
        name: "Cell".into(),
    };
    let default = Term::StructLit(
        cell.clone(),
        vec![
            (
                "f_mode".into(),
                Term::Ctor {
                    module: "main".into(),
                    ty: "Mode".into(),
                    variant: "Empty".into(),
                },
            ),
            ("f_bytes".into(), Term::ListLit(Carrier::Int, vec![])),
        ],
    );
    let empty = Term::ListLit(cell, vec![]);
    assert_eq!(
        normalized(&d, eq(seq_get(empty, int(0)), default)),
        Term::True
    );
}

#[test]
fn equation_and_opened_predicate_keep_independent_quantifier_scopes() {
    use crate::term::{and, imp, infix, le, lt, Op};
    use crate::GoalBinder;
    let defs = definitions(r#"
spec fn bounded(k: int) -> bool { forall |i in 0..k| i < k }
fn main() {}
"#);
    let limit = Bv::new("i");
    let g = Goal {
        binders: vec![GoalBinder {
            bv: limit.clone(),
            carrier: Carrier::Int,
            source: "bound".into(),
        }],
        hyps: vec![],
        claim: infix(Op::Iff, Term::True, call("bounded", vec![limit.var()])),
    };
    let out = defs.recursive_equations(&g).unwrap();
    let check = |t: &Term| {
        let Term::Forall(i, Carrier::Int, body) = t else { panic!("{t:?}") };
        assert_ne!(i.id, limit.id);
        let upper = lt(i.var(), limit.var());
        assert_eq!(**body, imp(and(le(int(0), i.var()), upper.clone()), upper));
        i.id
    };
    let equation = out.hyps.iter().find(|h| h.origin == "guarded recursive definition equation").unwrap();
    let Term::Infix(Op::Iff, _, rhs) = &equation.term else { panic!("{equation:?}") };
    assert_eq!(&out.claim, rhs.as_ref());
    let fresh = defs.separate_predicate_claim(&out).unwrap();
    assert_ne!(check(&fresh), check(rhs));
    let mut loose = out.clone();
    loose.binders.clear();
    assert!(defs.separate_predicate_claim(&loose).is_none());
    let mut missing = out.clone();
    missing.hyps.clear();
    assert!(defs.separate_predicate_claim(&missing).is_none());
}

#[test]
fn unfolding_twice_freshens_each_quantifier_and_payload_without_capturing_the_argument() {
    use crate::term::{and, Pat};
    use crate::{GoalBinder, Hyp};
    let d = definitions(
        r#"
spec fn present(x: Option<u8>, k: int) -> bool {
    exists |i in 0..k| match x {
        Some(v) => i == v,
        None => false,
    }
}
fn main() {}
"#,
    );
    let x = Bv::new("v");
    let limit = Bv::new("i");
    let binders = vec![
        GoalBinder {
            bv: x.clone(),
            carrier: Carrier::Option(Box::new(Carrier::Int)),
            source: "input".into(),
        },
        GoalBinder {
            bv: limit.clone(),
            carrier: Carrier::Int,
            source: "bound".into(),
        },
    ];
    let predicate = call("present", vec![x.var(), limit.var()]);
    let g = Goal {
        binders,
        hyps: vec![Hyp {
            term: predicate.clone(),
            origin: "premise".into(),
        }],
        claim: predicate,
    };
    let out = d.unfold(&g).unwrap();
    let names = |t: &Term| {
        let Term::Exists(i, Carrier::Int, body) = t else {
            panic!("{t:?}")
        };
        let Term::Infix(crate::term::Op::And, range, case) = body.as_ref() else {
            panic!("{body:?}")
        };
        assert_eq!(
            **range,
            and(
                crate::term::le(int(0), i.var()),
                crate::term::lt(i.var(), limit.var())
            )
        );
        let Term::Match(subject, arms) = case.as_ref() else {
            panic!("{case:?}")
        };
        assert_eq!(**subject, x.var());
        let [(Pat::Some(Some(v)), present), (Pat::None, absent)] = arms.as_slice() else {
            panic!()
        };
        assert_eq!(*present, eq(i.var(), v.var()));
        assert_eq!(*absent, Term::False);
        [i.id, v.id]
    };
    let ids = [
        names(&out.hyps[0].term),
        names(&out.claim),
        [x.id, limit.id],
    ];
    assert_eq!(
        ids.into_iter()
            .flatten()
            .collect::<std::collections::BTreeSet<_>>()
            .len(),
        6
    );
    let opened = d.open_existential(&out, 0).unwrap();
    assert_eq!(opened.binders.len(), 3);
    assert_eq!(opened.claim, out.claim);
    assert!(d.open_existential(&opened, 0).is_err());
    assert!(d.open_existential(&out, 1).is_err());
    let Term::Exists(i, c, body) = &out.claim else {
        panic!()
    };
    assert!(d.instantiate_scoped(&out, i, c, body, &x).is_err());
    assert!(d
        .instantiate_scoped(&out, i, c, body, &Bv::new("i"))
        .is_err());
    assert!(d.instantiate_scoped(&out, &limit, c, body, &limit).is_err());
    assert!(d.instantiate_scoped(&out, i, c, body, &limit).is_ok());
}

#[test]
fn closed_word_operations_match_machine_results_at_signed_and_unsigned_edges() {
    let d = definitions(
        r#"
spec fn mix(x:u8,y:u8) -> u8 { ((x +% y) *% 3 -% y) ^ (!x & y) }
spec fn shift(x:i8) -> i8 { (x >> 2) | (x << 3) }
spec fn signed(x:u8) -> i8 { x as% i8 }
spec fn has(s:Seq<u8>, n:int) -> bool {
    exists |i in 0..s.len()| s[i] == n
}
fn main() {}
"#,
    );
    let samples = [0u8, 1, 63, 127, 128, 254, 255];
    for x in samples {
        for y in samples {
            let expected = x.wrapping_add(y).wrapping_mul(3).wrapping_sub(y) ^ (!x & y);
            assert_eq!(
                normalized(&d, eq(call("mix", vec![int(x), int(y)]), int(expected))),
                Term::True
            );
        }
        let signed = x as i8;
        assert_eq!(
            normalized(&d, eq(call("signed", vec![int(x)]), int(signed))),
            Term::True
        );
        assert_eq!(
            normalized(
                &d,
                eq(
                    call("shift", vec![int(signed)]),
                    int((signed >> 2) | (signed << 3))
                )
            ),
            Term::True
        );
    }
    for values in [&samples[..], &samples[3..], &samples[..0]] {
        let list = Term::ListLit(Carrier::Int, values.iter().copied().map(int).collect());
        for x in samples {
            let expected = if values.contains(&x) {
                Term::True
            } else {
                Term::False
            };
            assert_eq!(
                normalized(&d, call("has", vec![list.clone(), int(x)])),
                expected
            );
        }
    }
}

#[test]
fn record_updates_preserve_sibling_fields_and_require_declared_carriers() {
    let d = definitions(TYPES);
    let mode = |variant: &str| Term::Ctor {
        module: "main".into(),
        ty: "Mode".into(),
        variant: variant.into(),
    };
    let bytes = Term::ListLit(Carrier::Int, vec![int(13), int(21)]);
    // Deliberately supply fields in the opposite order to the type declaration.
    let original = Term::StructLit(
        Carrier::Named {
            module: "main".into(),
            name: "Cell".into(),
        },
        vec![
            ("f_bytes".into(), bytes.clone()),
            ("f_mode".into(), mode("Empty")),
        ],
    );
    let update = |field: &str, value| {
        Term::StructUpdate(Box::new(original.clone()), field.into(), Box::new(value))
    };
    let field = |record, name: &str| Term::Proj(Box::new(record), name.into());
    let changed = update("f_mode", mode("Full"));
    assert_eq!(
        normalized(&d, eq(field(changed.clone(), "f_mode"), mode("Full"))),
        Term::True
    );
    assert_eq!(
        normalized(&d, eq(field(changed.clone(), "f_bytes"), bytes)),
        Term::True
    );
    assert_eq!(normalized(&d, eq(original.clone(), changed)), Term::False);
    // An ill-typed update must not prove even an observation of a sibling.
    for bad in [
        update("f_missing", int(1)),
        update("f_bytes", int(1)),
        update("f_mode", mode("Missing")),
    ] {
        assert_ne!(
            normalized(&d, eq(field(bad, "f_mode"), mode("Empty"))),
            Term::True
        );
    }
}
