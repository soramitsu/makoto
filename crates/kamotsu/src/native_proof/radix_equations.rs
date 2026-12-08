//! Consequences of three checked recursive equations: a fixed count of marked
//! digits, the length of an integer in radix B, and its shortest marked encoding.
//! Declarations are matched on distinct symbolic parameters. Calls subsequently
//! need the same list, start position, value and radix where appropriate.
use std::collections::BTreeSet;
use ukehi::term::{app, eq, imp, infix, int, le, lt, seq_get, Bv, Carrier, Op, Term};
use ukehi::{DefinitionBodies, Goal, Hyp};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Form {
    Marked,
    Length(i128),
    Shortest(i128),
    Power,
}
fn bin(o: Op, a: &Term, b: &Term) -> Term {
    infix(o, a.clone(), b.clone())
}
fn ite(c: Term, y: Term, n: Term) -> Term {
    Term::Ite(Box::new(c), Box::new(y), Box::new(n))
}
fn number(t: &Term) -> Option<i128> {
    if let Term::Int(n) = t {
        i128::try_from(n).ok()
    } else {
        None
    }
}
fn conjunct(t: &Term, needed: &Term) -> bool {
    if t == needed {
        return true;
    }
    matches!(t,Term::Infix(Op::And,a,b) if conjunct(a,needed)||conjunct(b,needed))
}
fn form(defs: &DefinitionBodies, head: &Term) -> Option<Form> {
    let Term::SpecFn { module, name } = head else {
        return None;
    };
    if defs.recursive_refusal(module, name).is_some() {
        return None;
    }
    let (params, result) = defs.datatypes().signature(module, name)?;
    if !matches!(params.len(), 1 | 2 | 3 | 6) {
        return None;
    }
    let vars: Vec<_> = params.iter().map(|_| Bv::new("argument")).collect();
    let xs: Vec<_> = vars.iter().map(|x| x.var()).collect();
    let outer = vars.iter().map(|v| v.id).collect::<BTreeSet<_>>();
    let body = defs.observed_body(&app(head.clone(), xs.clone()), &outer)?;
    classify(head, params, result, &xs, &body)
}
fn classify(
    head: &Term,
    params: &[Carrier],
    result: &Carrier,
    xs: &[Term],
    body: &Term,
) -> Option<Form> {
    let Term::Ite(domain, yes, no) = body else {
        return None;
    };
    let call = |args| app(head.clone(), args);
    let one = int(1);
    let zero = int(0);
    if let [base, n] = xs {
        let valid = ukehi::term::and(bin(Op::Gt, base, &zero), bin(Op::Ge, n, &zero));
        let tail = call(vec![base.clone(), bin(Op::Sub, n, &one)]);
        let expected = ite(
            eq(n.clone(), zero.clone()),
            one.clone(),
            bin(Op::Mul, base, &tail),
        );
        return (params == [Carrier::Int, Carrier::Int]
            && result == &Carrier::Int
            && domain.as_ref() == &valid
            && **no == zero
            && yes.as_ref() == &expected)
            .then_some(Form::Power);
    }
    if let [v] = &xs[..] {
        if params != [Carrier::Int]
            || result != &Carrier::Int
            || **domain != bin(Op::Ge, v, &zero)
            || **no != zero
        {
            return None;
        }
        let Term::Ite(c, _, _) = yes.as_ref() else {
            return None;
        };
        let Term::Infix(Op::Lt, _, bound) = c.as_ref() else {
            return None;
        };
        let base = number(bound)?;
        if !(2..=65536).contains(&base) {
            return None;
        }
        let next = call(vec![bin(Op::Div, v, bound)]);
        let exact = ite(
            bin(Op::Lt, v, bound),
            one.clone(),
            bin(Op::Add, &one, &next),
        );
        return (yes.as_ref() == &exact).then_some(Form::Length(base));
    }
    if result != &Carrier::Prop
        || **no != Term::False
        || params.first() != Some(&Carrier::List(Box::new(Carrier::Int)))
        || params[1..].iter().any(|p| p != &Carrier::Int)
    {
        return None;
    }
    match &xs[..] {
        [s, at, n, b, m, v] => {
            if !conjunct(domain, &bin(Op::Ge, n, &zero)) {
                return None;
            }
            let digit = eq(
                seq_get(s.clone(), at.clone()),
                bin(Op::Add, m, &bin(Op::Mod, v, b)),
            );
            let tail = call(vec![
                s.clone(),
                bin(Op::Add, at, &one),
                bin(Op::Sub, n, &one),
                b.clone(),
                m.clone(),
                bin(Op::Div, v, b),
            ]);
            let expected = ite(
                eq(n.clone(), zero),
                Term::True,
                ite(digit, tail, Term::False),
            );
            (yes.as_ref() == &expected).then_some(Form::Marked)
        }
        [s, at, v] => {
            let Term::Infix(Op::And, wf, positive) = domain.as_ref() else {
                return None;
            };
            let Term::Forall(i, Carrier::Int, body) = wf.as_ref() else {
                return None;
            };
            let length = ukehi::term::seq_len(s.clone());
            if crate::native_proof::instances::cell_interval(i, body) != Some((s, &length, 0, 255))
                || positive.as_ref() != &bin(Op::Ge, v, &zero)
            {
                return None;
            }
            let Term::Ite(bound, selected, other) = yes.as_ref() else {
                return None;
            };
            let valid = ite(
                le(zero.clone(), at.clone()),
                lt(at.clone(), length),
                Term::False,
            );
            if **other != Term::False || bound.as_ref() != &valid {
                return None;
            }
            let Term::Ite(c, _, _) = selected.as_ref() else {
                return None;
            };
            let Term::Infix(Op::Lt, _, b) = c.as_ref() else {
                return None;
            };
            let base = number(b)?;
            if !(2..=65536).contains(&base) {
                return None;
            }
            let read = seq_get(s.clone(), at.clone());
            let digit = eq(read.clone(), bin(Op::Add, b, &bin(Op::Mod, v, b)));
            let tail = call(vec![s.clone(), bin(Op::Add, at, &one), bin(Op::Div, v, b)]);
            let exact = ite(
                bin(Op::Lt, v, b),
                eq(read, v.clone()),
                ite(digit, tail, Term::False),
            );
            (selected.as_ref() == &exact).then_some(Form::Shortest(base))
        }
        _ => None,
    }
}
fn add(g: &mut Goal, t: Term) {
    g.hyps.push(Hyp {
        term: t,
        origin: "length and terminal byte of an admitted radix recurrence".into(),
    })
}

// For a nonnegative input the length recurrence counts its divisions by B
// until the quotient is below B. Along a true shortest encoding every earlier
// cell lies in [B,2B), and the last lies in [0,B). A non-initial last digit is
// positive since its parent quotient was at least B. The marked prefix has
// every one of its first k cells >= B, by induction on its checked count.
pub(super) fn project(g: &mut Goal, defs: &DefinitionBodies) -> Option<()> {
    if g.hyps.len() > 256 {
        return None;
    }
    let mut marked = vec![];
    let mut probes = 32usize;
    let mut minimal = vec![];
    let mut lengths = vec![];
    let mut work = 8192usize;
    for h in &g.hyps {
        if let Term::App(head, args) = &h.term {
            if matches!(args.len(), 3 | 6) {
                probes = probes.checked_sub(1)?;
                match form(defs, head) {
                    Some(Form::Marked) => marked.push(args.clone()),
                    Some(Form::Shortest(base)) => minimal.push((base, args.clone())),
                    _ => {}
                }
            }
        }
        let mut stack = vec![&h.term];
        while let Some(t) = stack.pop() {
            work = work.checked_sub(1)?;
            if let Term::App(f, args) = t {
                if args.len() == 1 && matches!(f.as_ref(), Term::SpecFn { .. }) {
                    probes = probes.checked_sub(1)?;
                    if let Some(Form::Length(base)) = form(defs, f) {
                        if !lengths.iter().any(|(_, v)| v == t) {
                            lengths.push((base, t.clone()))
                        }
                    }
                }
            }
            match t {
                Term::Infix(Op::Eq | Op::Add | Op::Sub, a, b) => {
                    stack.extend([a.as_ref(), b.as_ref()])
                }
                _ => {}
            }
        }
    }
    if marked.len() > 4 || minimal.len() > 4 || lengths.len() > 4 {
        return None;
    }
    for (b, bytes) in minimal {
        let [list, start, value] = &bytes[..] else {
            continue;
        };
        for (radix, count) in &lengths {
            if b != *radix
                || !matches!(count,Term::App(_,xs) if xs.as_slice()==std::slice::from_ref(value))
            {
                continue;
            }
            for args in &marked {
                let [l, at, k, divisor, marker, _] = &args[..] else {
                    continue;
                };
                if list != l
                    || start != at
                    || number(divisor) != Some(b)
                    || !number(marker).is_some_and(|m| m >= b)
                {
                    continue;
                }
                // k is nonnegative by the marked predicate's checked guard.
                add(g, lt(k.clone(), count.clone()));
                let offset = match k {
                    Term::Infix(Op::Sub, end, start) if start.as_ref() == at => *end.clone(),
                    _ => bin(Op::Add, at, k),
                };
                let read = seq_get(l.clone(), offset);
                add(g, imp(lt(int(0), k.clone()), le(int(1), read.clone())));
                // With at least one earlier digit, if v is below twice B^k,
                // its final quotient is exactly one. Emit only powers fitting
                // the host integer, keeping the arithmetic conditions explicit.
                let mut power = 1_i128;
                for i in 1..=10 {
                    let Some(p) = power.checked_mul(b) else { break };
                    power = p;
                    let Some(limit) = power.checked_mul(2) else {
                        break;
                    };

                    let has_upper = g.hyps.iter().any(|h| match &h.term {
                        Term::Infix(op @ (Op::Lt | Op::Le), v, c) if v.as_ref() == value => {
                            number(c).is_some_and(|n| {
                                if *op == Op::Lt {
                                    n <= limit
                                } else {
                                    n < limit
                                }
                            })
                        }
                        _ => false,
                    });
                    if !has_upper {
                        continue;
                    }
                    let guard = eq(k.clone(), int(i));
                    add(g, imp(guard, eq(read.clone(), int(1))));
                }
                return Some(());
            }
        }
    }
    None
}

// Compose the observed aligned word from its earlier marked digits and final
// cell. The high product is bounded separately, so the unsigned OR does not
// discard bits. The low part is strictly below its alignment.
fn read_construction(
    g: &Goal,
    defs: &DefinitionBodies,
    marked: &[Term],
    obs: &[&Term],
) -> Option<Vec<Term>> {
    let [list, at, k, base, _, low] = marked else {
        return None;
    };
    let b = number(base)?;
    if b <= 1 || !(b as u128).is_power_of_two() {
        return None;
    }
    let Term::Infix(Op::Sub, pos, start) = k else {
        return None;
    };
    if start.as_ref() != at {
        return None;
    }
    let length = ukehi::term::seq_len(list.clone());
    if !g.hyps.iter().any(|h|matches!(&h.term,Term::Forall(i,Carrier::Int,body) if crate::native_proof::instances::cell_interval(i,body)==Some((list,&length,0,255)))){return None}
    let capacity = g.hyps.iter().find_map(|h| {
        let Term::Infix(Op::Lt, v, power) = &h.term else {
            return None;
        };
        let Term::App(head, args) = power.as_ref() else {
            return None;
        };
        (v.as_ref() == low
            && args.as_slice() == [base.clone(), k.clone()]
            && form(defs, head) == Some(Form::Power))
        .then_some(power.as_ref())
    })?;
    for t in obs {
        let Term::App(head, args) = t else { continue };
        let packed = match (form(defs, head)?, args.as_slice()) {
            (Form::Length(bb), [p]) if bb == b => p,
            (Form::Shortest(bb), [s, a, p]) if bb == b && s == list && a == at => p,
            _ => continue,
        };
        let Term::App(f, parts) = packed else {
            continue;
        };
        let [Term::Nat(w), Term::BFalse, lo, prod] = parts.as_slice() else {
            continue;
        };
        let w = u32::try_from(w).ok()?;
        if f.as_ref() != &Term::Const("Makoto.bor") || !(1..=64).contains(&w) || lo != low {
            continue;
        }
        let Term::Infix(Op::Mul, field, pow) = prod else {
            continue;
        };
        let Term::App(pow2, e) = pow.as_ref() else {
            continue;
        };
        let [exponent] = e.as_slice() else { continue };
        let bits = i128::from(b.trailing_zeros());
        if pow2.as_ref() != &Term::Const("Makoto.pow2") || exponent != &bin(Op::Mul, k, &int(bits))
        {
            continue;
        }
        let Term::App(mask, ms) = field.as_ref() else {
            continue;
        };
        let [Term::Nat(mw), Term::BFalse, byte, limit] = ms.as_slice() else {
            continue;
        };
        let mw = u32::try_from(mw).ok()?;
        if mask.as_ref() != &Term::Const("Makoto.band")
            || !(1..=64).contains(&mw)
            || (1_i128 << mw) < b
            || number(limit) != Some(b - 1)
            || byte != &seq_get(list.clone(), *pos.clone())
        {
            continue;
        }
        let conditions = vec![
            le(int(0), at.clone()),
            le(at.clone(), *pos.clone()),
            lt(*pos.clone(), length.clone()),
            le(int(0), low.clone()),
            lt(low.clone(), capacity.clone()),
            le(int(0), byte.clone()),
            lt(byte.clone(), base.clone()),
            imp(
                infix(Op::Ne, exponent.clone(), int(0)),
                infix(Op::Ne, *field.clone(), int(0)),
            ),
            le(exponent.clone(), int(w)),
            lt(prod.clone(), int(1_i128 << w)),
        ];
        let sufficient = conditions.into_iter().reduce(ukehi::term::and)?;
        let mut conclusions = vec![];
        for call in obs {
            let Term::App(h, args) = call else { continue };
            match (form(defs, h)?, args.as_slice()) {
                (Form::Length(bb), [v]) if bb == b && v == packed => conclusions.push(imp(
                    sufficient.clone(),
                    eq((*call).clone(), bin(Op::Add, k, &int(1))),
                )),
                (Form::Shortest(bb), [s, a, v])
                    if bb == b && s == list && a == at && v == packed =>
                {
                    conclusions.push(imp(sufficient.clone(), (*call).clone()))
                }
                _ => {}
            }
        }
        return Some(conclusions);
    }
    None
}
// A final update stores the quotient after k full marked digits. If that
// quotient is a single digit, and nonzero for k>0, the complete value has
// precisely k+1 digits. The update leaves its earlier cells intact.
pub(super) fn construction(g: &Goal, defs: &DefinitionBodies) -> Option<Vec<Term>> {
    let mut observed = vec![];
    let mut probes = 32usize;
    let mut stack = vec![&g.claim];
    let mut budget = 8192usize;
    while let Some(t) = stack.pop() {
        budget = budget.checked_sub(1)?;
        if let Term::App(f, args) = t {
            if matches!(f.as_ref(), Term::SpecFn { .. }) && matches!(args.len(), 1 | 3) {
                probes = probes.checked_sub(1)?;
                if !observed.contains(&t) && form(defs, f).is_some() {
                    observed.push(t)
                }
            }
        }
        stack.extend(crate::native_proof::cases::children(t));
    }
    if observed.is_empty() || observed.len() > 8 {
        return None;
    }
    for h in &g.hyps {
        let Term::App(mark, old) = &h.term else {
            continue;
        };
        let [list, at, k, base, marker, value] = old.as_slice() else {
            continue;
        };
        let Some(b) = number(base) else { continue };
        if base != marker || !(2..=65536).contains(&b) || form(defs, mark) != Some(Form::Marked) {
            continue;
        }
        if let Some(laws) = read_construction(g, defs, old, &observed) {
            return Some(laws);
        }
        let Term::Infix(Op::Sub, pos, start) = k else {
            continue;
        };
        if start.as_ref() != at {
            continue;
        }
        for other in &g.hyps {
            let Term::Infix(Op::Eq, left, right) = &other.term else {
                continue;
            };
            for term in [left, right] {
                let Term::App(update, operands) = term.as_ref() else {
                    continue;
                };
                let [pre, index, digit] = operands.as_slice() else {
                    continue;
                };
                if update.as_ref() != &Term::Const("Makoto.Seq.update")
                    || pre != list
                    || index != pos.as_ref()
                {
                    continue;
                }
                let Term::Infix(Op::Div, x, power) = digit else {
                    continue;
                };
                let Term::App(head, params) = power.as_ref() else {
                    continue;
                };
                if x.as_ref() != value
                    || params.as_slice() != [base.clone(), k.clone()]
                    || form(defs, head) != Some(Form::Power)
                {
                    continue;
                }
                let after = term.as_ref();
                let len = ukehi::term::seq_len(after.clone());
                if !g.hyps.iter().any(|h|matches!(&h.term,Term::Forall(i,Carrier::Int,body) if crate::native_proof::instances::cell_interval(i,body)==Some((after,&len,0,255)))){continue}
                let mut conditions = vec![
                    le(int(0), value.clone()),
                    le(int(0), at.clone()),
                    le(at.clone(), index.clone()),
                    lt(index.clone(), ukehi::term::seq_len(pre.clone())),
                    le(int(0), digit.clone()),
                    lt(digit.clone(), base.clone()),
                    imp(bin(Op::Gt, index, at), bin(Op::Gt, digit, &int(0))),
                ];
                let derived = observed
                    .iter()
                    .filter_map(|t| {
                        let Term::App(head, args) = t else {
                            return None;
                        };
                        match form(defs, head)? {
                            Form::Length(radix)
                                if radix == b && args.as_slice() == std::slice::from_ref(value) =>
                            {
                                Some(eq((*t).clone(), bin(Op::Add, k, &int(1))))
                            }
                            Form::Shortest(radix)
                                if radix == b
                                    && args.as_slice()
                                        == [after.clone(), at.clone(), value.clone()] =>
                            {
                                Some((*t).clone())
                            }
                            _ => None,
                        }
                    })
                    .collect::<Vec<_>>();
                if derived.is_empty() {
                    continue;
                }
                // Every entry of this returned implication is re-established
                // before the caller adds either recursive conclusion.
                let antecedent = conditions.drain(..).reduce(ukehi::term::and)?;
                let mut laws: Vec<_> = derived
                    .into_iter()
                    .map(|claim| imp(antecedent.clone(), claim))
                    .collect();
                // Both in-range replacement and an out-of-range total update
                // preserve list length in the emitted sequence prelude.
                laws.push(imp(Term::True, eq(len, ukehi::term::seq_len(pre.clone()))));
                return Some(laws);
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn a_length_schema_checks_the_divisor_domain_and_both_result_branches() {
        let v = Bv::new("v").var();
        let head = Term::SpecFn {
            module: "arbitrary".into(),
            name: "measure".into(),
        };
        let equation = |divisor, cutoff, off| {
            ite(
                bin(Op::Ge, &v, &int(0)),
                ite(
                    lt(v.clone(), int(cutoff)),
                    int(1),
                    bin(
                        Op::Add,
                        &int(1),
                        &app(head.clone(), vec![bin(Op::Div, &v, &int(divisor))]),
                    ),
                ),
                int(off),
            )
        };
        let recognized = |t| {
            classify(
                &head,
                &[Carrier::Int],
                &Carrier::Int,
                std::slice::from_ref(&v),
                &t,
            )
        };
        assert_eq!(recognized(equation(17, 17, 0)), Some(Form::Length(17)));
        for (d, b, off) in [(16, 17, 0), (17, 16, 0), (17, 17, 1), (1, 1, 0)] {
            assert_eq!(recognized(equation(d, b, off)), None);
        }
    }

    #[test]
    fn complete_words_replay_only_in_range_untruncated_digits() {
        for width in 1..=8 {
            let modulus = 1_u64 << width;
            for radix in [2_u64, 4, 8] {
                let mut power = 1_u64;
                let mut k = 0;
                while power <= modulus {
                    for low in 0..power {
                        for digit in 0..radix {
                            if digit * power >= modulus || (k > 0 && digit == 0) {
                                continue;
                            }
                            let value = (low | digit * power) % modulus;
                            let mut x = value;
                            let mut encoded = vec![];
                            while x >= radix {
                                encoded.push(radix + x % radix);
                                x /= radix;
                            }
                            encoded.push(x);
                            let mut want = Vec::new();
                            let mut part = low;
                            for _ in 0..k {
                                want.push(radix + part % radix);
                                part /= radix;
                            }
                            want.push(digit);
                            assert_eq!(want, encoded);
                            assert_eq!(value / power, digit);
                        }
                    }
                    power *= radix;
                    k += 1;
                }
            }
        }
    }
    #[test]
    fn emitted_intervals_follow_actual_digits_in_small_bases() {
        // Enumerate every encoded integer, every marked-prefix length and every
        // following cell. In particular a zero non-initial last byte is rejected.
        for radix in 2_i128..=9 {
            for value in 0_i128..=2047 {
                let mut x = value;
                let mut cells = Vec::new();
                while x >= radix {
                    cells.push(radix + x % radix);
                    x /= radix;
                }
                cells.push(x);
                for k in 0..=cells.len() {
                    if !cells[..k].iter().all(|c| *c >= radix) {
                        continue;
                    }
                    assert!(k < cells.len());
                    if k == 0 {
                        continue;
                    }
                    assert!(cells[k] >= 1);
                    if value < 2 * radix.pow(k as u32) {
                        assert_eq!(cells[k], 1)
                    }
                }
            }
        }
    }
}

#[cfg(test)]
#[path = "radix_tests.rs"]
mod radix_tests;
