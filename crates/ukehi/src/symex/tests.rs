use super::*;
use makoto_front::{check_package, source_map, Options};

fn obligations(source: &str, proof: &str) -> Obligations {
    let files = [("src/main.mkt", source.as_bytes()), ("src/main.proof.mkt", proof.as_bytes())];
    let checked = check_package(&files, &Options { package: "scope".into(), granted: None })
        .unwrap_or_else(|ds| panic!("{}", ds.render(&source_map(&files))));
    crate::enumerate(&checked.program).unwrap()
}

const MATCH: &str = r#"
spec fn choose(data: Seq<int>, pos: Option<usize>, active: bool) -> bool {
    match pos {
        Some(n) => if active { forall |k in 0..data[n]| data[k] != 0 } else { true },
        _ => data[0] == 0,
    }
}
fn main() {}
"#;
const WRITE: &str = r#"
#[derive(Copy)]
struct Cell { data: [u8; 2], tally: u8 }
fn clear(v: &mut u8) ensures v == 0 { v = 0; }
fn edit(c: &mut Cell, reset: bool)
    ensures c.tally == old(c).tally
{
    if reset { clear(&mut c.tally); } else { c.data[0] = 9; }
}
fn main() {}
"#;
const PROOF: &str = r#"
lemma local(limit: int)
    ensures true
{
    assert forall |i in 0..limit| i != 0 ==> 20 / i <= 20 by {
        if i == 1 { assert i == 1; } else { assume i > 1; }
    };
    assert limit == limit;
}
"#;
const RECURSIVE: &str = r#"
spec fn visit(o: Option<u8>, n: int, m: int) -> bool
    decreases n, m
{
    match o {
        Some(v) => {
            let next = m - v as int;
            n <= 0 || visit(None, n, next)
        },
        None => if n > 0 { visit(None, n - 1, m) } else { true },
    }
}
fn main() {}
"#;

fn goals<'a>(os: &'a Obligations, item: &str, class: Class) -> Vec<&'a Goal> {
    os.list.iter().filter(|o| o.item == item && o.class == class).map(|o| &o.goal).collect()
}

fn variables<const N: usize>(goal: &Goal) -> [Term; N] {
    goal.binders.iter().map(|b| b.bv.var()).collect::<Vec<_>>().try_into().expect("goal's bound variables")
}

fn assert_fact(goal: &Goal, expected: Term) {
    assert!(goal.hyps.iter().any(|h| h.term == expected), "missing {expected:?} among {:?}", goal.hyps);
}

fn in_range(index: Term, upper: Term) -> Term {
    and(le(int(0), index.clone()), lt(index, upper))
}

#[test]
fn a_quantified_match_checks_its_endpoint_before_opening_the_binder() {
    for lower in [0, 1] {
        let source = MATCH.replace("k in 0..", &format!("k in {lower}.."));
        let os = obligations(&source, "");
        let [endpoint, body, fallback] = goals(&os, "main::choose", Class::SpecWf).try_into().unwrap();
        let [data, pos, active, n] = variables(endpoint);
        let tag = eq(app1("Option.isSome", pos.clone()), Term::BTrue);
        assert_fact(endpoint, tag.clone());
        assert_fact(endpoint, eq(pos.clone(), app1("some", n.clone())));
        assert_fact(endpoint, eq(active.clone(), Term::BTrue));
        assert_eq!(endpoint.claim, in_range(n.clone(), seq_len(data.clone())));

        let [_, _, _, _, k] = variables(body);
        let (ranges, earlier) = body.hyps.split_last().unwrap();
        assert_eq!(earlier, endpoint.hyps);
        assert_eq!(ranges.term, and(le(int(lower), k.clone()), lt(k.clone(), seq_get(data.clone(), n))));
        assert_eq!(body.claim, in_range(k, seq_len(data.clone())));

        // The wildcard arm excludes Some. Neither the payload nor the quantified
        // variable, conditional premise or bound from the other arm survives here.
        assert_eq!(variables(fallback), [data.clone(), pos, active]);
        let [parameter_wf, wildcard] = fallback.hyps.as_slice() else { panic!("{fallback:?}") };
        assert_eq!(parameter_wf, &endpoint.hyps[0]);
        assert_eq!(wildcard.term, not(tag));
        assert_eq!(fallback.claim, in_range(int(0), seq_len(data)));
    }
}

#[test]
fn joined_writes_rebuild_the_original_struct_and_guard_each_new_version() {
    let os = obligations(WRITE, "");
    let [end] = goals(&os, "main::edit", Class::Postcondition).try_into().unwrap();
    let [original, reset, callee_value, after_call, checked_index, after_store, joined] = variables(end);
    let yes = eq(reset.clone(), Term::BTrue);
    let no = eq(reset, Term::BFalse);
    let field = |root, name: &str| Term::Proj(Box::new(root), name.into());
    let updated = |name: &str, value| Term::StructUpdate(Box::new(original.clone()), name.into(), Box::new(value));

    assert_fact(end, imp(yes.clone(), eq(callee_value.clone(), int(0))));
    assert_fact(end, imp(yes.clone(), eq(after_call.clone(), updated("f_tally", callee_value))));
    assert_fact(end, imp(no.clone(), eq(checked_index.clone(), int(0))));
    let bytes = field(original.clone(), "f_data");
    let updated_bytes = app(Term::Const("Makoto.Seq.update"), vec![bytes.clone(), checked_index, int(9)]);
    assert_fact(end, imp(no.clone(), eq(after_store.clone(), updated("f_data", updated_bytes))));
    assert_fact(end, imp(yes, eq(joined.clone(), after_call)));
    assert_fact(end, imp(no.clone(), eq(joined.clone(), after_store)));
    assert_eq!(end.claim, eq(field(joined, "f_tally"), field(original, "f_tally")));

    let [bounds] = goals(&os, "main::edit", Class::Bounds).try_into().unwrap();
    assert_fact(bounds, no);
    assert_eq!(bounds.claim, lt(int(0), seq_len(bytes)));

    // An early return in the clearing arm removes that arm and its write-back
    // from the remaining path. Each return now has its own final referent.
    let early = WRITE.replace("clear(&mut c.tally);", "clear(&mut c.tally); return;");
    let os = obligations(&early, "");
    let [cleared, stored] = goals(&os, "main::edit", Class::Postcondition).try_into().unwrap();
    let [original, reset, _, cleared_version] = variables(cleared);
    let [_, _, _, stored_version] = variables(stored);
    assert_fact(cleared, eq(reset.clone(), Term::BTrue));
    assert_fact(stored, eq(reset, Term::BFalse));
    assert_eq!(cleared.claim, eq(field(cleared_version, "f_tally"), field(original.clone(), "f_tally")));
    assert_eq!(stored.claim, eq(field(stored_version, "f_tally"), field(original, "f_tally")));
    assert!(stored.hyps.iter().all(|h| !h.origin.contains("summary of")));
}

#[test]
fn assert_forall_exports_only_the_closed_proposition() {
    for operator in [Op::Ne, Op::Eq] {
        let proof = PROOF.replace("i != 0", if operator == Op::Ne { "i != 0" } else { "i == 0" });
        let os = obligations("fn main() {}", &proof);
        let [defined] = goals(&os, "main::local", Class::SpecWf).try_into().unwrap();
        let [conclusion, inner, following] = goals(&os, "main::local", Class::Assert).try_into().unwrap();
        let [limit, i] = variables(defined);
        let guard = |i| infix(operator, i, int(0));
        let consequence = |i| le(infix(Op::Div, int(20), i), int(20));
        let test = eq(i.clone(), int(1));
        let [range, assumption] = defined.hyps.as_slice() else { panic!("{defined:?}") };
        assert_eq!(range.term, in_range(i.clone(), limit.clone()));
        assert_eq!(assumption.term, guard(i.clone()));
        // The source guard can require i == 0, but the divisor still owes i != 0.
        assert_eq!(defined.claim, infix(Op::Ne, i.clone(), int(0)));
        assert_eq!(inner.claim, test);
        assert_fact(conclusion, imp(not(test), infix(Op::Gt, i.clone(), int(1))));
        assert_eq!(conclusion.claim, consequence(i));
        assert_eq!(variables(following), [limit.clone()]);
        let [export] = following.hyps.as_slice() else { panic!("{following:?}") };
        let Term::Forall(bv, Carrier::Int, body) = &export.term else { panic!("{export:?}") };
        assert_eq!(**body, imp(in_range(bv.var(), limit.clone()), imp(guard(bv.var()), consequence(bv.var()))));
        assert_eq!(following.claim, eq(limit.clone(), limit));
        assert_eq!(os.ledger.len(), 1);
        assert_eq!(os.ledger[0].kind, LedgerKind::Assume);
    }
}

#[test]
fn recursive_pattern_payload_and_let_feed_the_second_lexicographic_measure() {
    // The first component is unchanged on the Some edge. Forwarding m unchanged
    // as well must leave the literal m < m in the second alternative.
    for decrease in [true, false] {
        let source = if decrease { RECURSIVE.to_owned() } else { RECURSIVE.replace("m - v as int", "m") };
        let os = obligations(&source, "");
        let [some, none] = goals(&os, "main::visit", Class::Termination).try_into().unwrap();
        let [o, n, m, payload] = variables(some);
        let tag = app1("Option.isSome", o.clone());
        assert_fact(some, eq(tag.clone(), Term::BTrue));
        assert_fact(some, eq(o, app1("some", payload.clone())));
        assert_fact(some, not(le(n.clone(), int(0))));
        let claim = |next_n: Term, next_m: Term| {
            infix(
                Op::Or,
                and(le(int(0), n.clone()), lt(next_n.clone(), n.clone())),
                and(eq(next_n, n.clone()), and(le(int(0), m.clone()), lt(next_m, m.clone()))),
            )
        };
        let next_m = if decrease { infix(Op::Sub, m.clone(), payload) } else { m.clone() };
        assert_eq!(some.claim, claim(n.clone(), next_m));
        assert_eq!(none.binders.len(), 3);
        assert_fact(none, eq(tag, Term::BFalse));
        assert_fact(none, infix(Op::Gt, n.clone(), int(0)));
        assert_eq!(none.claim, claim(infix(Op::Sub, n.clone(), int(1)), m.clone()));
    }
}

#[path = "flows.rs"]
mod flows;
