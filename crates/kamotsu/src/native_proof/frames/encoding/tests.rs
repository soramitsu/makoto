use super::*;
use ukehi::term::{app, Bv, Term};
use ukehi::GoalBinder;

const SOURCE: &str = r#"
spec fn width(v: int) -> int requires v >= 0 decreases v {
    if v < 128 { 1 } else { 1 + width(v / 128) }
}
spec fn digits(s: Seq<u8>, at: int, v: int) -> bool requires v >= 0 decreases v {
    0 <= at < s.len() && (if v < 128 { s[at] == v } else {
        s[at] == 128 + v % 128 && digits(s, at + 1, v / 128)
    })
}
spec fn fixed(s: Seq<u8>, at: int, w: int) -> int
    requires 0 <= at && 0 <= w && at+w <= s.len() decreases w {
    if w == 0 { 0 } else { s[at] as int + 256 * fixed(s, at+1, w-1) }
}
spec fn encoding(s: Seq<u8>, at: int, end: int, mode: bool, v: int) -> bool {
    0 <= at < end <= s.len() && v >= 0 && (if mode {
       end == at+width(v) && digits(s,at,v)
    } else { end == at+8 && fixed(s,at,8)==v })
}
"#;
fn table(src: &str) -> DefinitionBodies {
    let checked = makoto_front::check_package(
        &[
            ("src/main.mkt", b"fn main() {}"),
            ("src/main.spec.mkt", src.as_bytes()),
        ],
        &makoto_front::Options {
            package: "encoding".into(),
            granted: None,
        },
    )
    .unwrap();
    DefinitionBodies::from_program(&checked.program).unwrap()
}
fn encoded(s: Term) -> Term {
    app(
        Term::SpecFn {
            module: "main".into(),
            name: "encoding".into(),
        },
        vec![s, int(0), int(1), Term::BTrue, int(5)],
    )
}
fn g(slot: i128, take_frame: bool, valid_ranges: bool) -> Goal {
    let s = Bv::new("bytes");
    let r = Bv::new("bytes");
    let i = Bv::new("i");
    let range = and(le(int(0), i.var()), lt(i.var(), seq_len(s.var())));
    let outside = infix(
        Op::Or,
        lt(i.var(), int(slot)),
        infix(Op::Ge, i.var(), int(slot + 1)),
    );
    let q = Term::Forall(
        i.clone(),
        Carrier::Int,
        Box::new(imp(
            range,
            imp(
                outside,
                eq(seq_get(r.var(), i.var()), seq_get(s.var(), i.var())),
            ),
        )),
    );
    let mut terms = vec![
        encoded(s.var()),
        eq(seq_len(s.var()), int(2)),
        eq(seq_len(r.var()), int(2)),
        within(&s.var(), 0, 255),
    ];
    if take_frame {
        terms.push(q);
    }
    if valid_ranges {
        terms.push(within(&r.var(), 0, 255));
    }
    Goal {
        binders: [&s, &r]
            .into_iter()
            .map(|b| GoalBinder {
                bv: b.clone(),
                carrier: Carrier::List(Box::new(Carrier::Int)),
                source: "bytes".into(),
            })
            .collect(),
        hyps: terms
            .into_iter()
            .map(|term| Hyp {
                term,
                origin: String::new(),
            })
            .collect(),
        claim: encoded(r.var()),
    }
}
#[test]
fn induction_uses_the_complete_regenerated_recurrences_and_wrapper() {
    assert_eq!(
        table(SOURCE).encoded_prefix_ranges("main", "encoding"),
        Some(BTreeSet::from([(0, 255)]))
    );
    assert_eq!(table(SOURCE).radix_codec_radix("main", "digits"), Some(128));
    assert_eq!(
        table(SOURCE).prefix_codec("main", "encoding"),
        Some(("main".into(), "digits".into()))
    );
    for (old, new) in [
        ("s[at] == v", "s[at] >= v"),
        ("128 + v % 128", "v % 128"),
        ("s[at] == v", "s[at] == 0"),
        ("0 <= at < s.len()", "at < s.len()"),
    ] {
        let defs = table(&SOURCE.replace(old, new));
        assert!(defs.radix_codec_radix("main", "digits").is_none(), "{new}");
    }
    for (old, new) in [
        ("1 + width(v / 128)", "0 + width(v / 128)"),
        ("s[at] == v", "s[at + 1] == v"),
        ("digits(s, at + 1, v / 128)", "digits(s, at + 2, v / 128)"),
        ("w == 0 { 0 }", "w == 0 { s[at] as int }"),
        ("end == at+8", "end == at+7"),
        ("end == at+width(v)", "end <= at+width(v)"),
    ] {
        let changed = SOURCE.replace(old, new);
        assert_ne!(changed, SOURCE);
        let defs = table(&changed);
        assert!(
            defs.encoded_prefix_ranges("main", "encoding").is_none(),
            "{new}"
        );
    }
}
#[test]
fn an_overwrite_inside_the_encoding_or_an_untyped_tail_byte_leaves_the_claim_open() {
    let defs = table(SOURCE);
    for (slot, frame, domain, valid) in [
        (1, true, true, true),
        (0, true, true, false),
        (1, false, true, false),
        (1, true, false, false),
    ] {
        let goal = g(slot, frame, domain);
        let result =
            crate::native_proof::witness(crate::native_proof::Translation::Frames, &defs, &goal);
        assert_eq!(
            result.is_ok(),
            valid,
            "slot {slot}, frame {frame}, domain {domain}: {result:?}"
        );
        if let Ok(weights) = result {
            let (rows, _) = super::super::matrices(&goal, &defs).unwrap();
            assert!(rows
                .iter()
                .zip(&weights)
                .all(|(rows, w)| crate::native_proof::kernel::check(rows, w).unwrap()));
        }
    }
}

#[test]
fn changing_a_stored_byte_inside_the_encoding_refuses_the_same_conclusion() {
    let defs = table(SOURCE);
    for (slot, good) in [(1, true), (0, false)] {
        let before = Term::ListLit(Carrier::Int, vec![int(5), int(0)]);
        let after = app(
            Term::Const("Makoto.Seq.update"),
            vec![before.clone(), int(slot), int(6)],
        );
        let mut goal = Goal {
            binders: vec![],
            hyps: vec![Hyp {
                term: encoded(before),
                origin: String::new(),
            }],
            claim: encoded(after),
        };
        defs.compute(&mut goal);
        assert_eq!(goal.claim, if good { Term::True } else { Term::False });
        assert_eq!(
            crate::native_proof::witness(crate::native_proof::Translation::Direct, &defs, &goal)
                .is_ok(),
            good
        );
    }
}

fn pair(which: usize, positive: bool) -> Goal {
    let s = Bv::new("s");
    let different = Bv::new("s");
    let at = Bv::new("at");
    let offset = Bv::new("at");
    let mode = Bv::new("mode");
    let other_mode = Bv::new("mode");
    let n = Bv::new("end");
    let m = Bv::new("end");
    let v = Bv::new("v");
    let w = Bv::new("v");
    let list = Carrier::List(Box::new(Carrier::Int));
    let sorts = [
        (&s, list.clone()),
        (&different, list),
        (&at, Carrier::Int),
        (&offset, Carrier::Int),
        (&mode, Carrier::Bool),
        (&other_mode, Carrier::Bool),
        (&n, Carrier::Int),
        (&m, Carrier::Int),
        (&v, Carrier::Int),
        (&w, Carrier::Int),
    ];
    let first = vec![s.var(), at.var(), n.var(), mode.var(), v.var()];
    let mut next = vec![s.var(), at.var(), m.var(), mode.var(), w.var()];
    match which {
        0 => {}
        1 => next[0] = different.var(),
        2 => next[1] = offset.var(),
        3 => next[3] = other_mode.var(),
        _ => unreachable!(),
    }
    let f = |xs| {
        app(
            Term::SpecFn {
                module: "main".into(),
                name: "encoding".into(),
            },
            xs,
        )
    };
    let second = f(next);
    let mut hyps = vec![
        f(first),
        if positive {
            second
        } else {
            imp(Term::False, second)
        },
    ];
    if which == 3 {
        hyps.push(eq(mode.var(), Term::BTrue));
    }
    Goal {
        binders: sorts
            .into_iter()
            .map(|(b, carrier)| GoalBinder {
                bv: b.clone(),
                carrier,
                source: String::new(),
            })
            .collect(),
        hyps: hyps
            .into_iter()
            .map(|term| Hyp {
                origin: String::new(),
                term,
            })
            .collect(),
        claim: and(eq(n.var(), m.var()), eq(v.var(), w.var())),
    }
}

#[test]
fn uniqueness_needs_two_positive_calls_and_every_shared_input() {
    use crate::native_proof::{codec, kernel, lower, search};
    let defs = table(SOURCE);
    for which in 0..4 {
        let original = pair(which, true);
        let mut out = codec::strengthen(&original, &defs).unwrap();
        assert!(out.hyps.len() > original.hyps.len());
        // The implication is the only derived premise. Drop opaque calls;
        // the remaining arithmetic must require every guard (including list
        // equality, which the arithmetic fragment conservatively omits).
        out.hyps.drain(..2);
        let checked = lower::lower_with_notes(&out).ok().is_some_and(|(rows, _)| {
            rows.iter()
                .all(|r| search::refute(r).is_some_and(|w| kernel::check(r, &w).unwrap()))
        });
        assert_eq!(checked, which == 0, "input variation {which}");
    }
    assert!(codec::strengthen(&pair(0, false), &defs).is_err());
    let changed = table(&SOURCE.replace("s[at] == v", "s[at] >= v"));
    assert!(codec::strengthen(&pair(0, true), &changed).is_err());
}

fn outside(s: &Term, r: &Term, lower: i128, upper: i128) -> Term {
    let i = Bv::new("index");
    let domain = and(le(int(0), i.var()), lt(i.var(), seq_len(s.clone())));
    let untouched = infix(
        Op::Or,
        lt(i.var(), int(lower)),
        infix(Op::Ge, i.var(), int(upper)),
    );
    let same = eq(seq_get(s.clone(), i.var()), seq_get(r.clone(), i.var()));
    Term::Forall(i, Carrier::Int, Box::new(imp(domain, imp(untouched, same))))
}

#[test]
fn composing_writes_proves_containment_and_every_intermediate_read_bound() {
    let defs = DefinitionBodies::default();
    let [s, m, r] = [Bv::new("list"), Bv::new("list"), Bv::new("list")];
    for (last, mid_len, positive, expected) in [
        (3, 5, true, true),
        (2, 5, true, false),
        (3, 3, true, false),
        (3, 5, false, false),
    ] {
        let second = outside(&m.var(), &r.var(), 2, 3);
        let g = Goal {
            binders: [&s, &m, &r]
                .into_iter()
                .map(|b| GoalBinder {
                    bv: b.clone(),
                    carrier: Carrier::List(Box::new(Carrier::Int)),
                    source: String::new(),
                })
                .collect(),
            hyps: [
                eq(seq_len(s.var()), int(5)),
                eq(seq_len(m.var()), int(mid_len)),
                outside(&s.var(), &m.var(), 1, 2),
                if positive {
                    second
                } else {
                    Term::Not(Box::new(second))
                },
            ]
            .into_iter()
            .map(|term| Hyp {
                term,
                origin: String::new(),
            })
            .collect(),
            claim: outside(&s.var(), &r.var(), 1, last),
        };
        let witness =
            crate::native_proof::witness(crate::native_proof::Translation::Frames, &defs, &g);
        assert_eq!(
            witness.is_ok(),
            expected,
            "{last}, {mid_len}, {positive}: {witness:?}"
        );
        if let Ok(w) = witness {
            let (rows, _) = super::super::matrices(&g, &defs).unwrap();
            assert!(rows
                .iter()
                .zip(w)
                .all(|(r, w)| crate::native_proof::kernel::check(r, &w).unwrap()));
        }
    }
}

#[test]
fn a_contiguous_range_must_cover_every_untouched_index() {
    let s = Bv::new("list");
    let r = Bv::new("list");
    let i = Bv::new("i");
    let facts = |first| {
        let bounds = and(le(int(first), i.var()), lt(i.var(), seq_len(s.var())));
        let cells = eq(seq_get(r.var(), i.var()), seq_get(s.var(), i.var()));
        Term::Forall(i.clone(), Carrier::Int, Box::new(imp(bounds, cells)))
    };
    let defs = DefinitionBodies::default();
    for (first, valid) in [(2, true), (3, false)] {
        let g = Goal {
            binders: [&s, &r]
                .into_iter()
                .map(|v| GoalBinder {
                    bv: v.clone(),
                    carrier: Carrier::List(Box::new(Carrier::Int)),
                    source: String::new(),
                })
                .collect(),
            hyps: [facts(first), eq(seq_len(s.var()), int(4))]
                .into_iter()
                .map(|term| Hyp {
                    term,
                    origin: String::new(),
                })
                .collect(),
            claim: outside(&s.var(), &r.var(), 0, 2),
        };
        assert!(chain::sufficient(&g, &g.claim, &defs).is_some());
        let w = crate::native_proof::witness(crate::native_proof::Translation::Frames, &defs, &g);
        assert_eq!(w.is_ok(), valid, "{first}: {w:?}");
    }
}

#[test]
fn a_concrete_prefix_determines_only_forced_option_payloads() {
    use ukehi::term::{app1, Pat};
    let defs = table(SOURCE);
    let o = Bv::new("result");
    let x = Bv::new("value");
    let bytes = Term::ListLit(Carrier::Int, vec![int(129), int(1)]);
    for (value, end, optional, want) in [
        (129, 2, false, true),
        (1, 2, false, false),
        (129, 1, true, false),
        (129, 2, true, false),
    ] {
        let pred = app(
            Term::SpecFn {
                module: "main".into(),
                name: "encoding".into(),
            },
            vec![bytes.clone(), int(0), int(end), Term::BTrue, x.var()],
        );
        let mut g = Goal {
            binders: vec![GoalBinder {
                bv: o.clone(),
                carrier: Carrier::Option(Box::new(Carrier::Int)),
                source: String::new(),
            }],
            hyps: vec![Hyp {
                term: Term::Match(
                    Box::new(o.var()),
                    vec![
                        (Pat::Some(Some(x.clone())), pred),
                        (Pat::None, if optional { Term::True } else { Term::False }),
                    ],
                ),
                origin: String::new(),
            }],
            claim: eq(o.var(), app1("some", int(value))),
        };
        defs.evaluate_encodings(&mut g);
        assert_eq!(
            g.claim == Term::True,
            want,
            "value {value} end {end} optional {optional}"
        );
    }
}

#[test]
fn a_true_radix_predicate_requires_an_in_range_nonzero_final_high_digit() {
    use ukehi::term::Pat;
    let defs = table(SOURCE);
    let option = Bv::new("result");
    let x = Bv::new("v");
    for (digits, must_be_none) in [
        (vec![255, 0], true),
        (vec![255], true),
        (vec![128, 1], false),
        (vec![0], false),
    ] {
        let cells = digits.into_iter().map(int).collect();
        let pred = app(
            Term::SpecFn {
                module: "main".into(),
                name: "digits".into(),
            },
            vec![Term::ListLit(Carrier::Int, cells), int(0), x.var()],
        );
        let mut g = Goal {
            binders: vec![GoalBinder {
                bv: option.clone(),
                carrier: Carrier::Option(Box::new(Carrier::Int)),
                source: String::new(),
            }],
            hyps: vec![Hyp {
                term: Term::Match(
                    Box::new(option.var()),
                    vec![(Pat::Some(Some(x.clone())), pred), (Pat::None, Term::True)],
                ),
                origin: String::new(),
            }],
            claim: eq(option.var(), Term::NoneLit(Carrier::Int)),
        };
        defs.evaluate_encodings(&mut g);
        assert_eq!(g.claim == Term::True, must_be_none);
    }
}

#[test]
fn a_tag_write_must_miss_the_entire_positive_field_and_preserve_its_element_domain() {
    use crate::native_proof::{kernel, search};
    let extra = r#"
spec fn field(s:Seq<u8>,at:int,end:int,mode:bool,data:Seq<u8>)->bool{
    0 <= at <= end-data.len() <= end <= s.len()
    && encoding(s,at,end-data.len(),mode,data.len())
    && s.subrange(end-data.len(),end)==data
}"#;
    let s = Bv::new("out");
    let data = Bv::new("bytes");
    let field = |s| {
        app(
            Term::SpecFn {
                module: "main".into(),
                name: "field".into(),
            },
            vec![s, int(1), int(3), Term::BTrue, data.var()],
        )
    };
    for (index, byte, model, ok) in [
        (0, 1, extra.to_string(), true),
        (1, 1, extra.to_string(), false),
        (2, 1, extra.to_string(), false),
        (0, 256, extra.to_string(), false),
        (
            0,
            1,
            extra.replace(
                "s.subrange(end-data.len(),end)==data",
                "s.subrange(0,end)==data",
            ),
            false,
        ),
    ] {
        let g = Goal {
            binders: [&s, &data]
                .into_iter()
                .map(|v| GoalBinder {
                    bv: v.clone(),
                    carrier: Carrier::List(Box::new(Carrier::Int)),
                    source: String::new(),
                })
                .collect(),
            hyps: [
                field(s.var()),
                within(&s.var(), 0, 255),
                eq(seq_len(s.var()), int(4)),
                eq(seq_len(data.var()), int(1)),
            ]
            .into_iter()
            .map(|term| Hyp {
                term,
                origin: String::new(),
            })
            .collect(),
            claim: field(app(
                Term::Const("Makoto.Seq.update"),
                vec![s.var(), int(index), int(byte)],
            )),
        };
        let defs = table(&format!("{SOURCE}{model}"));
        let result = super::super::field::preserve(&g, &defs);
        let accepts = result.as_ref().is_some_and(|r| {
            r.as_ref().is_ok_and(|rs| {
                rs.iter()
                    .all(|r| search::refute(r).is_some_and(|w| kernel::check(r, &w).unwrap()))
            })
        });
        assert_eq!(accepts, ok, "{index}/{byte}: {result:?}");
    }
}
