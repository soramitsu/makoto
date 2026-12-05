//! Exact base-two digit slices of an unsigned OR with an aligned high word.
use ukehi::term::{and, eq, imp, infix, int, le, lt, Op, Term};
fn pow(t: &Term) -> Option<i128> {
    let Term::Int(v) = t else { return None };
    let n = i128::try_from(v).ok()?;
    (n > 0 && (n as u128).is_power_of_two()).then_some(n)
}
fn word<'a>(t: &'a Term, op: &str) -> Option<(i128, &'a Term, &'a Term)> {
    let Term::App(f, args) = t else { return None };
    let [Term::Nat(w), Term::BFalse, l, r] = args.as_slice() else {
        return None;
    };
    let w = u32::try_from(w).ok()?;
    if !matches!(f.as_ref(),Term::Const(n) if *n==op) || !(1..=64).contains(&w) {
        return None;
    }
    Some((1i128 << w, l, r))
}
fn digit(x: Term, divisor: i128, radix: i128) -> Term {
    let v = if divisor == 1 {
        x
    } else {
        infix(Op::Div, x, int(divisor))
    };
    infix(Op::Mod, v, int(radix))
}
fn local(t: &Term, out: &mut Vec<Term>) {
    if let Some((width, a, b)) = word(t, "Makoto.band") {
        for (byte, mask) in [(a, b), (b, a)] {
            let Term::Int(mask) = mask else { continue };
            let Some(radix) = i128::try_from(mask).ok().and_then(|v| v.checked_add(1)) else {
                continue;
            };
            if radix <= 0 || radix > width || !(radix as u128).is_power_of_two() {
                continue;
            }
            out.push(eq(t.clone(), infix(Op::Mod, byte.clone(), int(radix))));
            out.push(imp(
                and(le(int(0), byte.clone()), lt(byte.clone(), int(radix))),
                eq(t.clone(), byte.clone()),
            ));
            let bounds = and(
                le(int(radix), byte.clone()),
                lt(byte.clone(), int(2 * radix)),
            );
            out.push(imp(
                bounds,
                eq(byte.clone(), infix(Op::Add, int(radix), t.clone())),
            ));
            out.push(and(le(int(0), t.clone()), lt(t.clone(), int(radix))));
            break;
        }
    }
    let Term::Infix(Op::Mod, inner, modulus) = t else {
        return;
    };
    let Some(b) = pow(modulus) else { return };
    let (combined, d) = match inner.as_ref() {
        Term::Infix(Op::Div, x, div) => {
            let Some(n) = pow(div) else { return };
            (x.as_ref(), n)
        }
        v => (v, 1),
    };
    let Some((width, a, c)) = word(combined, "Makoto.bor") else {
        return;
    };
    for (lo, high) in [(a, c), (c, a)] {
        let Term::Infix(Op::Mul, x, y) = high else {
            continue;
        };
        for (hi, scale) in [(x, y), (y, x)] {
            let Some(k) = pow(scale) else { continue };
            if d.checked_mul(b).is_some_and(|v| v <= k && v <= width) {
                out.push(eq(t.clone(), digit(lo.clone(), d, b)));
            } else if d == k && k <= width {
                let low = and(le(int(0), lo.clone()), lt(lo.clone(), int(k)));
                let top = and(
                    le(int(0), *hi.clone()),
                    lt(*hi.clone(), int(b.min(width / k))),
                );
                out.push(imp(and(low, top), eq(t.clone(), *hi.clone())));
            }
        }
    }
}
pub(in crate::native_proof) fn facts(t: &Term) -> Vec<Term> {
    fn collect(t: &Term, out: &mut Vec<Term>, fuel: &mut usize) {
        if *fuel == 0 || out.len() >= 24 {
            return;
        }
        *fuel -= 1;
        local(t, out);
        match t {
            Term::App(_, xs) => {
                for x in xs {
                    collect(x, out, fuel)
                }
            }
            Term::Infix(_, a, b) => {
                collect(a, out, fuel);
                collect(b, out, fuel)
            }
            Term::Not(a) | Term::Neg(a) => collect(a, out, fuel),
            _ => {}
        }
    }
    let mut result = vec![];
    collect(t, &mut result, &mut 512);
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{app, nat, Bid, Bv};

    // Interpret the small fixture independently using the fixed-width bitwise
    // semantics on arbitrary signed integer inputs.
    fn eval(t: &Term, inputs: [(Bid, i128); 2]) -> i128 {
        match t {
            Term::Int(n) => i128::try_from(n).unwrap(),
            Term::Var(b) => inputs.into_iter().find(|(id, _)| id == b).unwrap().1,
            Term::Infix(op, a, b) => {
                let (x, y) = (eval(a, inputs), eval(b, inputs));
                match op {
                    Op::Add => x + y,
                    Op::Mul => x * y,
                    Op::Div => x.div_euclid(y),
                    Op::Mod => x.rem_euclid(y),
                    Op::Eq => i128::from(x == y),
                    Op::Le => i128::from(x <= y),
                    Op::Lt => i128::from(x < y),
                    Op::And => i128::from(x != 0 && y != 0),
                    Op::Imp => i128::from(x == 0 || y != 0),
                    _ => unreachable!(),
                }
            }
            Term::App(f, xs) => {
                let [Term::Nat(w), Term::BFalse, a, b] = &xs[..] else {
                    unreachable!()
                };
                let width = u32::try_from(w).unwrap();
                let (x, y) = (eval(a, inputs), eval(b, inputs));
                let bits = match f.as_ref() {
                    Term::Const("Makoto.bor") => x | y,
                    Term::Const("Makoto.band") => x & y,
                    _ => unreachable!(),
                };
                bits.rem_euclid(1_i128 << width)
            }
            _ => unreachable!(),
        }
    }

    #[test]
    fn digit_fields_hold_across_carry_truncation_and_signed_inputs() {
        let (x, y) = (Bv::new("low"), Bv::new("high"));
        for w in 1..=5 {
            let size = 1i128 << w;
            let inputs = [
                -size - 1,
                -1,
                0,
                1,
                size / 2 - 1,
                size / 2,
                size - 1,
                size,
                size + 1,
            ];
            let word = |op, l, r| app(Term::Const(op), vec![nat(w), Term::BFalse, l, r]);
            for s in 0..=w {
                let scale = 1_i128 << s;
                let masked = word("Makoto.band", y.var(), int(scale - 1));
                let mut laws = facts(&masked);
                let high = infix(Op::Mul, y.var(), int(scale));
                for (a, b) in [(x.var(), high.clone()), (high, x.var())] {
                    let packed = word("Makoto.bor", a, b);
                    for d in 0..=w {
                        for r in 0..=w + 1 {
                            laws.extend(facts(&digit(packed.clone(), 1i128 << d, 1i128 << r)));
                        }
                    }
                }
                assert!(!laws.is_empty());
                for &l in &inputs {
                    for &h in &inputs {
                        for law in &laws {
                            assert_eq!(
                                eval(law, [(x.id, l), (y.id, h)]),
                                1,
                                "width={w}, scale={scale}, low={l}, high={h}, law={law:?}"
                            );
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn signed_words_and_nonbinary_scales_do_not_create_digit_laws() {
        let x = Bv::new("x");
        let y = Bv::new("y");
        let source = |signed, scale| {
            digit(
                app(
                    Term::Const("Makoto.bor"),
                    vec![nat(8), signed, x.var(), infix(Op::Mul, y.var(), int(scale))],
                ),
                1,
                2,
            )
        };
        assert!(facts(&source(Term::BTrue, 8)).is_empty());
        assert!(facts(&source(Term::BFalse, 3)).is_empty());
        assert!(!facts(&source(Term::BFalse, 8)).is_empty());
    }
}
