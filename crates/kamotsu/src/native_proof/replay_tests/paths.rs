use super::*;
const GUARDED: &str = r#"
spec fn step(n:int, data:[u8;2])->[u8;2]
    requires n >= 0
    decreases n
{ if n == 0 { data } else { step(n-1,data) } }
fn test(n:u8, a:[u8;2], b:[u8;2]) {
    assert forall |i in 0..2| (if n == 0 { b } else { step(n as int, a) })[i] <= 255;
}
fn main() {}
"#;
const HELPERS: &str = r#"
spec fn ok(x:int) -> int { x + 1 }
spec fn all(n:int, x:int) -> bool
    requires n >= 0
    decreases n
{ if n == 0 { true } else { ok(x-n) > 0 && all(n-1,x) } }
fn test(n:u8,x:u8,y:u8)
    requires x == y
    requires ok(x as int) == ok(y as int)
{
    assert all(n as int,x as int) == all(n as int,y as int);
}
fn main() {}
"#;
const REFUTE: &str = r#"
spec fn larger(x:int,y:int)->bool { x > y }
spec fn between(x:int,y:int)->bool { exists |i in x..y| larger(i,x) }
fn test(x:u8,y:u8)
    requires y <= x as int + 1
{ assert !between(x as int, y as int); }
fn main() {}
"#;
const STORE: &str = r#"
#[derive(Copy)]
struct Point { x:u8, y:u8 }
fn test(a:u8,b:u8,p:Point)
    requires (Point { x:a, y:b }) == p
    requires p == (Point { x:3, y:9 })
{
    assert a as int + b as int == 12;
}
fn main() {}
"#;
const CONDITIONAL: &str = r#"
fn test(a:&[u8], b:&[u8], active:u8) -> Option<usize>
    requires a.len() == b.len() && a.len() > 0
    requires active == 1 ==> (forall |i in 0..a.len()| a[i] == b[i])
    requires !(active == 1) ==> a == b
    ensures match result {
        Some(k) => k <= a.len() && a[0] == b[0],
        None => false,
    }
{ Some(a.len()) }
fn main() {}
"#;
const WORD: &str = r#"
#[derive(Copy)]
struct Word { lo: u8, hi: u8 }
fn test(x:u8, y:u8)
    requires x == 255 && y == 3
{
    let sum = (x +% y) *% y -% 1;
    let mask = (!x | y) ^ (x & y);
    let pair = Word { lo: sum, hi: mask };
    let word = ((pair.hi as u16) << 8) | (pair.lo as u16);
    let signed = -(pair.lo as i16);
    assert (word >> 1) == 2 && signed == -5;
}
fn main() {}
"#;
const OBJECT: &str = r#"
#[derive(Copy)]
struct Pair { x:u8, y:u8 }
spec fn reorder(n:int, p:Pair) -> Pair
    requires n >= 0
    decreases n
{
    if n == 0 { p } else if n == 1 { Pair { x:p.y, y:p.x } } else { reorder(n-2,p) }
}
fn test(n:u8,p:Pair)
    requires n == 1
{
    assert reorder(n as int,p) == (Pair { x:p.y, y:p.x });
}
fn main() {}
"#;
const RELATION: &str = r#"
#[derive(Copy)]
struct Pair { a:u8, b:u8 }
fn test(active:bool,x:Pair,y:Pair,z:Pair)
    requires z == (if active { x } else { y })
{
    assert z.a == (if active { x.a } else { y.a }) && z.b == (if active { x.b } else { y.b });
}
fn main() {}
"#;
const OPTION: &str = r#"
#[derive(Copy)]
struct Pair { a:u8,b:u8 }
fn test(x:Option<Pair>, y:Option<Pair>)
    requires x == y
    requires match x { Some(p) => p.a == 1 && p.b == 2, None => false }
{
    assert match y { Some(p) => p.a < p.b, None => false };
}
fn main() {}
"#;
const WRITER: &str = r#"
fn test(a:&mut [u8], b:&[u8], start:usize, n:usize)
    requires start <= a.len() && n <= a.len() as int - start as int && n <= b.len()
    ensures a.subrange(start,start+n) == b.subrange(0,n)
{
    let mut i:usize=0;
    while i<n
        invariant i<=n
        invariant forall |j in 0..i| a[start+j]==b[j]
        invariant forall |k in 0..a.len()| (k<start || k>=start+i) ==> a[k]==old(a)[k]
        decreases n-i
    {
        a[start+i]=b[i];
        i=i+1;
    }
}
fn main() {}
"#;

#[test]
fn a_changed_machine_word_requires_a_new_concrete_proof() {
    exercise(
        WORD,
        &WORD.replace("*% y -% 1", "*% y -% 2"),
        Class::Assert,
        Translation::ConcreteEncodings,
    );
}
#[test]
fn constructor_fields_follow_the_actual_recursive_branch() {
    exercise(
        OBJECT,
        &OBJECT.replace("x:p.y, y:p.x } } else", "x:p.x, y:p.y } } else"),
        Class::Assert,
        Translation::Recursive,
    );
}
#[test]
fn conditional_projections_and_option_aliases_use_the_selected_payload() {
    exercise(
        RELATION,
        &RELATION.replace("else { y.b }", "else { y.a }"),
        Class::Assert,
        Translation::Relational,
    );
    exercise(
        OPTION,
        &OPTION.replace("p.b == 2", "p.b == 0"),
        Class::Assert,
        Translation::Relational,
    );
}
#[test]
fn copy_postcondition_requires_the_entire_prefix() {
    exercise(
        WRITER,
        &WRITER.replace("0..i|", "1..i|"),
        Class::Postcondition,
        Translation::Frames,
    );
}
#[test]
fn induction_retains_both_return_values() {
    exercise(
        GUARDED,
        &GUARDED.replace("<= 255", "<= 254"),
        Class::Assert,
        Translation::Induction,
    );
}

#[test]
fn refuting_an_existential_requires_a_strict_enough_interval() {
    exercise(
        REFUTE,
        &REFUTE.replace("int + 1", "int + 2"),
        Class::Assert,
        Translation::Recursive,
    );
}

#[test]
fn an_unpacked_record_supplies_both_original_fields() {
    exercise(
        STORE,
        &STORE.replace("y:9", "y:8"),
        Class::Assert,
        Translation::ConcreteEncodings,
    );
}

#[test]
fn helper_equations_are_attached_to_their_own_arguments() {
    let (g, d) = generate(HELPERS);
    let o = &g
        .obligations
        .list
        .iter()
        .find(|o| o.class == Class::Assert)
        .unwrap()
        .goal;
    let expanded = d.recursive_equations(o).unwrap();
    let core = d.core_recursive_equations(o).unwrap();
    let helper = |h: &&ukehi::Hyp| h.origin == "canonical scalar helper equation";
    assert_eq!(core.hyps.iter().filter(helper).count(), 0);
    let helpers = expanded.hyps.iter().filter(helper).collect::<Vec<_>>();
    use ukehi::term::{infix, int, Op, Term};
    let n = o.binders[0].bv.var();
    let x = o.binders[1].bv.var();
    let y = o.binders[2].bv.var();
    let mut expected = vec![
        x.clone(),
        y.clone(),
        infix(Op::Sub, x, n.clone()),
        infix(Op::Sub, y, n),
    ];
    let mut results = std::collections::BTreeSet::new();
    for h in helpers {
        let Term::Infix(Op::Eq, l, r) = &h.term else {
            panic!("{h:?}")
        };
        let Term::Var(id) = l.as_ref() else {
            panic!("{l:?}")
        };
        assert!(results.insert(*id));
        let i = expected
            .iter()
            .position(|arg| **r == infix(Op::Add, arg.clone(), int(1)))
            .expect("helper applied to the expected argument");
        expected.remove(i);
    }
    assert!(expected.is_empty());
    exercise(
        HELPERS,
        &HELPERS
            .replace("requires x == y", "requires x <= y")
            .replace("ok(y as int)", "ok(x as int)"),
        Class::Assert,
        Translation::Recursive,
    );
}

#[test]
fn conditional_copy_needs_both_the_element_and_the_unchanged_list_paths() {
    for bad in [
        CONDITIONAL.replace("0..a.len()", "1..a.len()"),
        CONDITIONAL.replace("a == b", "a.len() == b.len()"),
    ] {
        exercise(
            CONDITIONAL,
            &bad,
            Class::Postcondition,
            Translation::FrameReturn,
        );
    }
}

const BOUNDED: &str = r#"
spec fn value(x:int) -> int { if x < 4 { x + 1 } else { 2 * x } }
fn test(a:&[u8], candidate:Option<u8>)
    requires a.len() == 2
    requires a[0] >= 1
    requires a[0] < 6
    requires match candidate {
        Some(k) => k == 1 && value(a[0] as int + 1) == 13,
        None => true,
    }
{
    assert match candidate { Some(_) => false, None => true };
}
fn main() {}
"#;
const COMPARE: &str = r#"
fn test(a:&[u8])
    requires a.len() == 3
    requires 1 <= a[0]
    requires a[0] < 5
    requires 5 <= a[1]
    requires a[1] <= 9
{
    assert a[0] < a[1] && a[1] > a[0] && !(a[1] <= a[0]);
}
fn main() {}
"#;
const LET_SUM: &str = r#"
fn test(x:u8,y:u8,a:&[u8])
    requires a.len() == 2
    requires a[1] == 12
    requires ({ let sum = a[1] as int; (x as int + y as int == sum && x == 4) })
{
    assert y == 8;
}
fn main() {}
"#;
const RANGE_REFUTE: &str = r#"
fn test(a:&[u8])
    requires a.len() == 3
    requires a[1] == 9
{
    assert exists |i in 0..a.len()| a[i] == 9;
}
fn main() {}
"#;
#[test]
fn partial_contexts_only_determine_observed_values() {
    for (src, correct, wrong) in [
        (BOUNDED, "== 13", "== 12"),
        (COMPARE, "5 <= a[1]", "4 <= a[1]"),
        (LET_SUM, "a[1] == 12", "a[1] == 11"),
        (RANGE_REFUTE, "a[1] == 9", "a[1] == 8"),
    ] {
        let reduced = |s: &str| {
            let (g, d) = generate(s);
            let mut o = g
                .obligations
                .list
                .into_iter()
                .find(|o| o.class == Class::Assert)
                .unwrap()
                .goal;
            d.evaluate_encodings(&mut o);
            o.claim
        };
        assert_eq!(reduced(src), ukehi::term::Term::True);
        let changed = src.replace(correct, wrong);
        assert_ne!(reduced(&changed), ukehi::term::Term::True);
        exercise(src, &changed, Class::Assert, Translation::ConcreteEncodings);
    }
}
