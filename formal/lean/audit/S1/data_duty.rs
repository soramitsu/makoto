//! The goals that Ukehi emits for the calls of recorded Core. Run in a
//! disposable source tree. For every accepted program of a folder it writes
//! the function, the statement and the locals of each `disjoint` goal: two
//! indices that differ, an index and a range that does not hold it, or two
//! ranges of which one is empty or ends before the other starts. After them
//! it writes the preconditions, with the number of the clause of the callee.
//! If Ukehi refuses the program, it writes the code of the first diagnostic.

use makoto_core::{LocalOrigin, Program};
use serde_json::{Value as Json, json};
use std::{env, fs, path::Path};
use ukehi::term::{Op, Spelling, Term};
use ukehi::{Class, Goal, Rules, enumerate_with};

/// The number of the compiler temporary that a variable stands for.
fn temporary(goal: &Goal, t: &Term) -> u32 {
    let Term::Var(id) = t else { panic!("not a variable: {t:?}") };
    let b = goal.binders.iter().find(|b| b.bv.id == *id).expect("a bound variable");
    let Spelling::Fixed(name) = &b.bv.spelling else { panic!("no name: {b:?}") };
    let (n, version) = name.strip_prefix('t').and_then(|s| s.split_once('_')).expect("a temporary");
    version.parse::<u32>().unwrap();
    n.parse().unwrap()
}

/// The comparisons of a disjunction, in order.
fn cases<'a>(t: &'a Term, out: &mut Vec<(Op, &'a Term, &'a Term)>) {
    match t {
        Term::Infix(Op::Or, a, b) => {
            cases(a, out);
            cases(b, out);
        }
        Term::Infix(op, a, b) => out.push((*op, a, b)),
        _ => panic!("another claim: {t:?}"),
    }
}

fn goals(p: &Program) -> Json {
    let all = match enumerate_with(p, Rules::V2) {
        Ok(all) => all,
        Err(e) => return json!(e[0].code),
    };
    let of = |o: &ukehi::Obligation| {
        let k = p.fns.iter().position(|f| f.name.to_string() == o.item).expect("a function");
        let local = |t: &Term| {
            let n = temporary(&o.goal, t);
            p.fns[k].locals.iter().position(|d| d.origin == LocalOrigin::Temp(n)).expect("a local")
        };
        let mut list = vec![];
        cases(&o.goal.claim, &mut list);
        let list: Vec<_> = list.into_iter().map(|(op, a, b)| (op, local(a), local(b))).collect();
        let names = match list[..] {
            [(Op::Ne, i, j)] => vec![i, j],
            [(Op::Lt, i, lo), (Op::Le, hi, j)] if i == j => vec![i, lo, hi],
            [(Op::Eq, a, b), (Op::Eq, c, d), (Op::Le, b2, c2), (Op::Le, d2, a2)] if (a, b, c, d) == (a2, b2, c2, d2) => vec![a, b, c, d],
            _ => panic!("another claim: {:?}", o.goal.claim),
        };
        json!([k, o.site.expect("a statement").0, names])
    };
    let mut list: Vec<Json> = all.list.iter().filter(|o| o.class == Class::Disjoint).map(of).collect();
    let mut last = (0, 0, 0);
    for o in all.list.iter().filter(|o| o.class == Class::Precondition) {
        let k = p.fns.iter().position(|f| f.name.to_string() == o.item).expect("a function");
        let site = o.site.expect("a statement").0;
        last = if (last.0, last.1) == (k, site) { (k, site, last.2 + 1) } else { (k, site, 0) };
        list.push(json!([k, site, [last.2]]));
    }
    json!(list)
}

fn main() {
    let folder = env::args_os().nth(1).unwrap();
    let mut names: Vec<_> = fs::read_dir(Path::new(&folder)).unwrap().map(|e| e.unwrap().path()).collect();
    names.sort();
    for path in names.iter().filter(|p| p.to_str().unwrap().ends_with(".accepted.json")) {
        let p: Program = serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
        fs::write(path.with_extension("duty"), serde_json::to_vec(&goals(&p)).unwrap()).unwrap();
    }
}
