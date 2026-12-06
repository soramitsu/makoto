// Lowering::visit records its post-increment counter and depth here.
thread_local! { static VISITS: std::cell::RefCell<Vec<(usize,usize)>> = const { std::cell::RefCell::new(Vec::new()) }; }

mod search {
    pub(super) fn refute(_: &[Vec<i128>]) -> Option<Vec<u32>> { unreachable!() }
}

use ukehi::term::{and, app1, eq, infix, int, not, Bv, Carrier, Op, Term};
use ukehi::{Goal, Hyp};

fn chain(n: usize) -> Term {
    (0..n).fold(Term::True, |t, _| not(t))
}

fn test(claim: Term, premises: Vec<Term>) {
    let goal = Goal { claim, binders: vec![],
        hyps: premises.into_iter().map(|term| Hyp {term, origin: String::new()}).collect() };
    let ok = match lower::lower_with_notes(&goal) {
        Ok((_, None)) => true,
        Err(e) if e == "native proof limit: term count or depth" => false,
        _ => panic!("unexpected exit"),
    };
    let calls = VISITS.take();
    let depths: Vec<_> = calls.into_iter().enumerate().map(|(i,(count,d))| {
        assert_eq!(count, i+1, "visit counter restarted between roots");
        d
    }).collect();
    println!("[{ok},{depths:?}]");
}

fn main() {
    let p = Bv::new("p");
    let z = Bv::new("z");
    let number = Term::Let(z.clone(), Carrier::Int, Box::new(Term::Neg(Box::new(int(5)))),
        Box::new(infix(Op::Add,z.var(),int(1))));
    let claim = Term::Let(p.clone(), Carrier::Prop, Box::new(infix(Op::Ge,number,int(0))),
        Box::new(and(p.var(),not(Term::False))));
    let boolean = eq(Term::BNot(Box::new(app1("Makoto.toBool",Term::False))),
                     app1("Makoto.toBool",not(Term::True)));
    let integer = eq(int(-7),Term::Neg(Box::new(Term::Neg(Box::new(int(-7))))));
    test(claim, vec![boolean,integer,and(Term::False,chain(2))]);
    for n in [127,128,129] { test(chain(n), vec![]) }
    test(Term::True, vec![and(chain(128),chain(2))]);
    // 1 + 63 × 64 visits before the final premise.
    for n in [61,62,63] {
        let mut premises = vec![chain(63); 63];
        premises.push(chain(n));
        test(Term::True, premises);
    }
}
