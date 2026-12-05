//! Instantiate an integer universal at the actual argument of an observed
//! read. Matching selects a witness only. Universal elimination retains every
//! original range guard, including when an index expression was inverted.
use super::instantiate::instance;
use std::collections::BTreeSet;
use ukehi::term::{and, infix, int, le, seq_len, Bid, Bv, Carrier, Op, Term};
use ukehi::{Goal, Hyp};

fn read(t: &Term) -> Option<(&Term, &Term)> {
    let Term::App(f, xs) = t else {
        return None;
    };
    match (f.as_ref(), xs.as_slice()) {
        (Term::Const("Makoto.Seq.get"), [s, i]) => Some((s, i)),
        _ => None,
    }
}
fn reads<'a>(t: &'a Term, out: &mut Vec<(&'a Term, &'a Term)>, fuel: &mut usize) {
    if *fuel == 0 || out.len() >= 48 {
        return;
    }
    *fuel -= 1;
    if let Some(obs) = read(t) {
        if !out.contains(&obs) {
            out.push(obs);
        }
    }
    match t {
        Term::Infix(_, a, b) | Term::StructUpdate(a, _, b) => {
            reads(a, out, fuel);
            reads(b, out, fuel);
        }
        Term::Neg(x) | Term::Not(x) | Term::Proj(x, _) | Term::BNot(x) => reads(x, out, fuel),
        Term::App(_, xs) | Term::ListLit(_, xs) => {
            for x in xs {
                reads(x, out, fuel);
            }
        }
        Term::Ite(c, a, b) | Term::CIte(_, c, a, b) => {
            reads(c, out, fuel);
            reads(a, out, fuel);
            reads(b, out, fuel);
        }
        Term::StructLit(_, fs) => {
            for (_, x) in fs {
                reads(x, out, fuel);
            }
        }
        _ => {}
    }
}

fn integer(t: &Term, outer: &BTreeSet<Bid>, left: &mut usize) -> bool {
    if *left == 0 {
        return false;
    }
    *left -= 1;
    match t {
        Term::Int(_) => true,
        Term::Var(id) => outer.contains(id),
        Term::Neg(x) => integer(x, outer, left),
        Term::Infix(Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Mod, a, b) => {
            integer(a, outer, left) && integer(b, outer, left)
        }
        _ => false,
    }
}
fn index(b: &Bv, pattern: &Term, actual: &Term, ints: &BTreeSet<Bid>) -> Option<Term> {
    if !integer(actual, ints, &mut 32) {
        return None;
    }
    if pattern == &b.var() {
        return Some(actual.clone());
    }
    let Term::Infix(op @ (Op::Add | Op::Sub), x, y) = pattern else {
        return None;
    };
    if let Term::Infix(o, a, c) = actual {
        if op == o {
            if x == a && y.as_ref() == &b.var() {
                return Some((**c).clone());
            }
            if y == c && x.as_ref() == &b.var() {
                return Some((**a).clone());
            }
        }
    }
    if x.as_ref() == &b.var() && integer(y, ints, &mut 16) {
        return Some(infix(
            if *op == Op::Add { Op::Sub } else { Op::Add },
            actual.clone(),
            (**y).clone(),
        ));
    }
    if y.as_ref() == &b.var() && integer(x, ints, &mut 16) {
        return Some(if *op == Op::Add {
            infix(Op::Sub, actual.clone(), (**x).clone())
        } else {
            infix(Op::Sub, (**x).clone(), actual.clone())
        });
    }
    None
}

/// Exact bounded integer-cell interval, before deciding whether it covers
/// a particular read or the entire sequence.
pub(super) fn cell_interval<'a>(
    b: &Bv,
    body: &'a Term,
) -> Option<(&'a Term, &'a Term, i128, i128)> {
    let Term::Infix(Op::Imp, lo, tail) = body else {
        return None;
    };
    let Term::Infix(Op::Imp, hi, p) = tail.as_ref() else {
        return None;
    };
    let idx = b.var();
    if lo.as_ref() != &le(int(0), idx.clone()) {
        return None;
    }
    let Term::Infix(Op::Lt, x, end) = hi.as_ref() else {
        return None;
    };
    if x.as_ref() != &idx {
        return None;
    }
    let Term::Infix(Op::And, l, h) = p.as_ref() else {
        return None;
    };
    let (Term::Infix(Op::Le, min, r), Term::Infix(Op::Le, v, max)) = (l.as_ref(), h.as_ref())
    else {
        return None;
    };
    let (Term::Int(min_n), Term::Int(max_n)) = (min.as_ref(), max.as_ref()) else {
        return None;
    };
    if r != v {
        return None;
    }
    let (s, i) = read(r)?;
    if i != &idx {
        return None;
    }
    Some((
        s,
        end,
        i128::try_from(min_n).ok()?,
        i128::try_from(max_n).ok()?,
    ))
}

// A list of integers reads as zero outside its bounds. A closed interval
// containing zero therefore holds at all indices if it holds over [0,len).
fn cells<'a>(b: &Bv, body: &'a Term, g: &Goal) -> Option<(&'a Term, Term, Term)> {
    let (s, end, min, max) = cell_interval(b, body)?;
    if min > 0 || max < 0 {
        return None;
    }
    let len = seq_len(s.clone());
    if end!=&len && !g.hyps.iter().any(|h|matches!(&h.term,Term::Infix(Op::Eq,a,b) if (a.as_ref()==&len&&b.as_ref()==end)||(b.as_ref()==&len&&a.as_ref()==end))){return None;}
    Some((s, int(min), int(max)))
}

pub(super) fn extend(goal: &mut Goal) -> Result<(), String> {
    let mut targets = vec![];
    let mut fuel = 8192;
    reads(&goal.claim, &mut targets, &mut fuel);
    if targets.is_empty() {
        return Ok(());
    }
    let outer = goal
        .binders
        .iter()
        .map(|b| b.bv.id)
        .collect::<BTreeSet<_>>();
    let ints = goal
        .binders
        .iter()
        .filter(|b| b.carrier == Carrier::Int)
        .map(|b| b.bv.id)
        .collect::<BTreeSet<_>>();
    let mut added = vec![];
    for h in &goal.hyps {
        let Term::Forall(b, Carrier::Int, body) = &h.term else {
            continue;
        };
        if outer.contains(&b.id) {
            return Err("universal index is already bound".into());
        }
        let mut pattern = vec![];
        reads(body, &mut pattern, &mut fuel);
        let wf = cells(b, body, goal);
        for &(s, i) in &targets {
            if let Some((list, lo, hi)) = &wf {
                if list == &s {
                    let value = ukehi::term::seq_get(s.clone(), i.clone());
                    let p = and(le(lo.clone(), value.clone()), le(value, hi.clone()));
                    if !added.contains(&p) {
                        added.push(p);
                    }
                    if added.len() >= 24 {
                        break;
                    }
                    continue;
                }
            }
            for &(list, k) in &pattern {
                if list != s {
                    continue;
                }
                let Some(v) = index(b, k, i, &ints) else {
                    continue;
                };
                if fuel < 256 || added.len() >= 24 {
                    break;
                }
                if let Some(t) = instance(body, &[(b.id, &v)], &outer, 0, &mut fuel)? {
                    if !added.contains(&t) {
                        added.push(t);
                    }
                }
            }
            if added.len() >= 24 {
                break;
            }
        }
        if fuel < 256 || added.len() >= 24 {
            break;
        }
    }
    goal.hyps.extend(added.into_iter().map(|term| Hyp {
        term,
        origin: "observed sequence cell".into(),
    }));
    Ok(())
}

#[cfg(test)]
mod tests{
    use super::*;
    use ukehi::term::{app,eq,imp,lt,seq_get,Bv};
    use ukehi::GoalBinder;
    fn g(end:Term,lo:i128)->Goal{
        let xs=Bv::new("xs");let j=Bv::new("j");let k=Bv::new("k");let at=seq_get(xs.var(),j.var());
        Goal{binders:vec![GoalBinder{bv:xs.clone(),carrier:Carrier::List(Box::new(Carrier::Int)),source:String::new()},GoalBinder{bv:k.clone(),carrier:Carrier::Int,source:String::new()}],hyps:vec![
            Hyp{origin:String::new(),term:eq(seq_len(xs.var()),int(4))},Hyp{origin:String::new(),term:Term::Forall(j.clone(),Carrier::Int,Box::new(imp(le(int(0),j.var()),imp(lt(j.var(),end),and(le(int(lo),at.clone()),le(at,int(255)))))))}],
            claim:le(int(lo),seq_get(xs.var(),k.var()))}
    }
    #[test]
    fn bounds_outside_the_quantified_range_respect_the_total_read_default(){
        for (end,lo,valid) in [(4,0,true),(2,0,false),(4,7,false)]{
            let mut goal=g(int(end),lo);
            extend(&mut goal).unwrap();
            assert_eq!(goal.hyps.iter().any(|h|matches!(&h.term,Term::Infix(Op::And,a,_) if a.as_ref()==&goal.claim)),valid);
        }
        let b=Bv::new("n");
        assert_eq!(index(&b,&b.var(),&app(Term::Const("some"),vec![int(2)]),&BTreeSet::new()),None);
    }
}
