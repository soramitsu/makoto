//! Every integer operation at its domain boundaries for every integer type, and exhaustively
//! for the 8-bit types, against a model written independently of the interpreter (exact
//! arithmetic over `BigInt`, ch. 01 §6.1).

use makoto_core::*;
use makoto_interp::*;
use makoto_validate::samples;
use num_bigint::BigInt;
use num_traits::{One, Signed, ToPrimitive, Zero};

#[derive(Debug, PartialEq)]
enum Expect {
    Int(i128),
    Bool(bool),
    Fault(&'static str),
}

fn big(v: i128) -> BigInt {
    BigInt::from(v)
}

fn range(t: IntTy) -> (BigInt, BigInt) {
    if t.signed() {
        let h = BigInt::one() << (t.bits() - 1);
        (-h.clone(), h - 1)
    } else {
        (BigInt::zero(), (BigInt::one() << t.bits()) - 1)
    }
}

fn in_range(t: IntTy, v: &BigInt) -> bool {
    let (lo, hi) = range(t);
    *v >= lo && *v <= hi
}

/// Reduce modulo 2^N into the type's range.
fn wrap(t: IntTy, v: &BigInt) -> i128 {
    let m = BigInt::one() << t.bits();
    let mut r = ((v % &m) + &m) % &m;
    if t.signed() && r >= (BigInt::one() << (t.bits() - 1)) {
        r -= &m;
    }
    r.to_i128().unwrap()
}

fn checked(t: IntTy, v: BigInt) -> Expect {
    if in_range(t, &v) {
        Expect::Int(v.to_i128().unwrap())
    } else {
        Expect::Fault("overflow")
    }
}

/// Two's-complement bits of `v` at width N, as a non-negative BigInt.
fn bits(t: IntTy, v: i128) -> BigInt {
    let m = BigInt::one() << t.bits();
    ((big(v) % &m) + &m) % &m
}

fn model(op: BinOp, t: IntTy, a: i128, b: i128) -> Expect {
    let (x, y) = (big(a), big(b));
    let n = t.bits() as i128;
    match op {
        BinOp::Add => checked(t, x + y),
        BinOp::Sub => checked(t, x - y),
        BinOp::Mul => checked(t, x * y),
        BinOp::AddWrap => Expect::Int(wrap(t, &(x + y))),
        BinOp::SubWrap => Expect::Int(wrap(t, &(x - y))),
        BinOp::MulWrap => Expect::Int(wrap(t, &(x * y))),
        BinOp::Div | BinOp::Rem => {
            let (lo, _) = range(t);
            if y.is_zero() || (t.signed() && x == lo && y == big(-1)) {
                return Expect::Fault("div_zero");
            }
            // Truncation toward zero, from absolute values.
            let q_abs = x.abs() / y.abs();
            let q = if (x.is_negative()) != (y.is_negative()) { -q_abs } else { q_abs };
            let r = &x - &q * &y;
            Expect::Int(if op == BinOp::Div { q } else { r }.to_i128().unwrap())
        }
        BinOp::Shl => {
            if b >= n {
                Expect::Fault("shift")
            } else {
                checked(t, x * (BigInt::one() << b as usize))
            }
        }
        BinOp::ShlWrap => {
            if b >= n {
                Expect::Fault("shift")
            } else {
                Expect::Int(wrap(t, &(x * (BigInt::one() << b as usize))))
            }
        }
        BinOp::Shr => {
            if b >= n {
                Expect::Fault("shift")
            } else {
                // floor(x / 2^b)
                let d = BigInt::one() << b as usize;
                let q = &x / &d;
                let q = if x.is_negative() && &q * &d != x { q - 1 } else { q };
                Expect::Int(q.to_i128().unwrap())
            }
        }
        BinOp::BitAnd => Expect::Int(wrap(t, &(bits(t, a) & bits(t, b)))),
        BinOp::BitOr => Expect::Int(wrap(t, &(bits(t, a) | bits(t, b)))),
        BinOp::BitXor => Expect::Int(wrap(t, &(bits(t, a) ^ bits(t, b)))),
        BinOp::Eq => Expect::Bool(a == b),
        BinOp::Ne => Expect::Bool(a != b),
        BinOp::Lt => Expect::Bool(a < b),
        BinOp::Le => Expect::Bool(a <= b),
        BinOp::Gt => Expect::Bool(a > b),
        BinOp::Ge => Expect::Bool(a >= b),
    }
}

const OPS: [BinOp; 20] = [
    BinOp::Add,
    BinOp::Sub,
    BinOp::Mul,
    BinOp::AddWrap,
    BinOp::SubWrap,
    BinOp::MulWrap,
    BinOp::Div,
    BinOp::Rem,
    BinOp::Shl,
    BinOp::ShlWrap,
    BinOp::Shr,
    BinOp::BitAnd,
    BinOp::BitOr,
    BinOp::BitXor,
    BinOp::Eq,
    BinOp::Ne,
    BinOp::Lt,
    BinOp::Le,
    BinOp::Gt,
    BinOp::Ge,
];

fn observed(run: &Run, t: IntTy) -> Expect {
    match &run.outcome {
        Outcome::Returned(Value::Int(v, vt)) => {
            assert_eq!(*vt, t);
            assert!(t.contains(*v));
            Expect::Int(*v)
        }
        Outcome::Returned(Value::Bool(b)) => Expect::Bool(*b),
        Outcome::Fault(f) => {
            // The fault is raised by the operation's own statement, `s0` of `main::op`, with
            // ordinal 1 of its class.
            assert_eq!(f.id(), format!("main::op#s0.{}.1", f.class.name()));
            Expect::Fault(f.class.name())
        }
        other => panic!("{other:?}"),
    }
}

fn check_binary(op: BinOp, t: IntTy, pairs: &[(i128, i128)]) {
    let (p, f) = samples::binary_op(op, t);
    let interp = Interpreter::new(&p).unwrap().with_contract_checking(false);
    let rhs_ty = if op.is_shift() { IntTy::U32 } else { t };
    let inputs: Vec<(Vec<Value>, Vec<SpecValue>)> =
        pairs.iter().map(|(a, b)| (vec![Value::Int(*a, t), Value::Int(*b, rhs_ty)], vec![])).collect();
    let runs = interp.run_function_batch(f, &inputs).unwrap();
    for ((a, b), run) in pairs.iter().zip(&runs) {
        assert_eq!(observed(run, t), model(op, t, *a, *b), "{op:?} at {t}: {a}, {b}");
    }
}

#[test]
fn binary_operations_exhaustively_on_8_bit_types() {
    for t in [IntTy::U8, IntTy::I8] {
        for op in OPS {
            let pairs: Vec<(i128, i128)> = if op.is_shift() {
                (t.min()..=t.max())
                    .flat_map(|a| (0..=12).chain([31, 32, 1000, u32::MAX as i128]).map(move |k| (a, k)))
                    .collect()
            } else {
                (t.min()..=t.max()).flat_map(|a| (t.min()..=t.max()).map(move |b| (a, b))).collect()
            };
            check_binary(op, t, &pairs);
        }
    }
}

fn boundary_values(t: IntTy) -> Vec<i128> {
    let mut v = vec![t.min(), t.min() + 1, -2, -1, 0, 1, 2, 3, 7, t.max() - 1, t.max(), t.max() / 2, t.max() / 2 + 1];
    if t.signed() {
        v.push(t.min() / 2);
        v.push(t.min() / 2 - 1);
    }
    v.push(1i128 << (t.bits() / 2));
    v.retain(|x| t.contains(*x));
    v.sort();
    v.dedup();
    v
}

#[test]
fn binary_operations_at_boundaries_of_every_type() {
    for t in IntTy::ALL {
        let vals = boundary_values(t);
        for op in OPS {
            let pairs: Vec<(i128, i128)> = if op.is_shift() {
                let n = t.bits() as i128;
                vals.iter()
                    .flat_map(|a| [0, 1, n / 2, n - 2, n - 1, n, n + 1, u32::MAX as i128].into_iter().map(move |k| (*a, k)))
                    .collect()
            } else {
                vals.iter().flat_map(|a| vals.iter().map(move |b| (*a, *b))).collect()
            };
            check_binary(op, t, &pairs);
        }
    }
}

#[test]
fn unary_operations_and_casts() {
    for t in IntTy::ALL {
        let vals: Vec<i128> = if t.bits() == 8 { (t.min()..=t.max()).collect() } else { boundary_values(t) };
        // Bitwise complement.
        let (p, f) = samples::unary_op(UnOp::BitNot, t);
        let interp = Interpreter::new(&p).unwrap();
        let inputs: Vec<_> = vals.iter().map(|a| (vec![Value::Int(*a, t)], vec![])).collect();
        for (a, run) in vals.iter().zip(interp.run_function_batch(f, &inputs).unwrap()) {
            let want = wrap(t, &(bits(t, -1) ^ bits(t, *a)));
            assert_eq!(run.outcome, Outcome::Returned(Value::Int(want, t)), "!{a} at {t}");
        }
        if t.signed() {
            let (p, f) = samples::unary_op(UnOp::Neg, t);
            let interp = Interpreter::new(&p).unwrap();
            for (a, run) in vals.iter().zip(interp.run_function_batch(f, &inputs).unwrap()) {
                assert_eq!(observed(&run, t), checked(t, -big(*a)), "-{a} at {t}");
            }
        }
        for to in IntTy::ALL {
            for wrapping in [false, true] {
                let (p, f) = samples::cast_op(t, to, wrapping);
                let interp = Interpreter::new(&p).unwrap();
                for (a, run) in vals.iter().zip(interp.run_function_batch(f, &inputs).unwrap()) {
                    let want = if wrapping { Expect::Int(wrap(to, &big(*a))) } else { checked(to, big(*a)) };
                    assert_eq!(observed(&run, to), want, "{a} as{} {to}", if wrapping { "%" } else { "" });
                }
            }
        }
    }
    let (p, f) = samples::unary_op(UnOp::Not, IntTy::U8);
    let interp = Interpreter::new(&p).unwrap();
    let runs = interp.run_function_batch(f, &[(vec![Value::Bool(true)], vec![]), (vec![Value::Bool(false)], vec![])]).unwrap();
    assert_eq!(runs[0].outcome, Outcome::Returned(Value::Bool(false)));
    assert_eq!(runs[1].outcome, Outcome::Returned(Value::Bool(true)));
}

#[test]
fn full_width_products() {
    let m = u64::MAX as i128;
    for (op, t, a, b) in [
        (BinOp::Mul, IntTy::U64, m, m),
        (BinOp::Mul, IntTy::U64, m, 1),
        (BinOp::MulWrap, IntTy::U64, m, m),
        (BinOp::Mul, IntTy::I64, i64::MIN as i128, -1),
        (BinOp::MulWrap, IntTy::I64, i64::MIN as i128, -1),
        (BinOp::Mul, IntTy::Usize, 1 << 32, 1 << 32),
        (BinOp::Mul, IntTy::Usize, 1 << 32, (1 << 32) - 1),
    ] {
        check_binary(op, t, &[(a, b)]);
    }
}
