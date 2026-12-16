//! Exercise exact Quantity arithmetic and the largest canonical decimal
//! under the interpreter's default execution and contract limits.
pub mod probe;
use makoto_core::{FnId, IntTy};
use makoto_interp::{Interpreter, Outcome, Value};
use probe::{bytes, checked, size, ty, word};
use std::collections::BTreeMap;

fn some(value: Value) -> Value {
    Value::Option(Some(Box::new(value)))
}

// Form 2^511 - 1 by doubling a decimal integer and adding one 511 times.
// The Quantity writer uses division on little-endian binary bytes.
fn largest_text() -> Vec<u8> {
    let mut digits = vec![0u8];
    for _ in 0..511 {
        let mut carry = 1;
        for d in &mut digits {
            let v = 2 * *d + carry;
            *d = v % 10;
            carry = v / 10;
        }
        if carry != 0 {
            digits.push(carry);
        }
    }
    let mut text: Vec<u8> = digits.into_iter().rev().map(|d| d + b'0').collect();
    assert_eq!(text.len(), 154);
    text.insert(text.len() - 28, b'.');
    text
}

fn main() {
    let (p, _) = probe::load();
    let vm = Interpreter::new(&p).unwrap();
    let kind = ty(&p, "quantity::Quantity");
    let amount = |m: &[u8; 64], s: u32| {
        Value::Struct(kind, vec![bytes(m), Value::Int(s.into(), IntTy::U32)])
    };
    let mut high = [255; 64];
    high[63] = 127;
    let mut one = [0; 64];
    one[0] = 1;
    let max = amount(&high, 0);
    let scaled = amount(&high, 28);
    let tiny = amount(&one, 28);
    let zero = amount(&[0; 64], 0);
    let mut results = BTreeMap::<&str, (usize, u64)>::new();
    let mut check = |name: &'static str, args: &[Value], expected: Value, output: Option<Value>| {
        let i = p
            .fns
            .iter()
            .position(|f| f.name.to_string() == name)
            .unwrap();
        let run = vm
            .run_function(FnId(i as u32), args, &[], &mut std::io::sink())
            .unwrap();
        let (count, held) = results.entry(name).or_default();
        *count += 1;
        let n = checked(&run, &format!("{name} call {count}"));
        assert!(n > 0);
        *held += n;
        assert_eq!(
            run.outcome,
            Outcome::Returned(expected),
            "{name} call {count}"
        );
        if let Some(after) = output {
            assert_eq!(run.referents[1], Some(after), "{name} call {count}");
        }
    };
    // Cancel at both ends of the mantissa range, requiring all 28 reductions.
    check(
        "quantity::checked_sub",
        &[tiny.clone(), tiny.clone()],
        some(zero.clone()),
        None,
    );
    check(
        "quantity::checked_sub",
        &[scaled.clone(), scaled.clone()],
        some(zero.clone()),
        None,
    );
    // Force a borrow across 63 bytes and a carry into the sign bit.
    let mut power = [0; 64];
    power[63] = 1;
    let mut below = [255; 64];
    below[63] = 0;
    check(
        "quantity::checked_sub",
        &[amount(&power, 0), amount(&one, 0)],
        some(amount(&below, 0)),
        None,
    );
    check(
        "quantity::checked_add",
        &[max.clone(), amount(&one, 0)],
        Value::Option(None),
        None,
    );
    // The largest u64 power of ten removes 19 places. With all count bits
    // set the product has no decimal zero to cancel and cannot be narrowed.
    check(
        "quantity::checked_mul_count",
        &[scaled.clone(), word(0)],
        some(zero),
        None,
    );
    check(
        "quantity::checked_mul_count",
        &[scaled.clone(), word(10u64.pow(19))],
        some(amount(&high, 9)),
        None,
    );
    check(
        "quantity::checked_mul_count",
        &[scaled.clone(), word(u64::MAX)],
        Value::Option(None),
        None,
    );
    check(
        "quantity::checked_add",
        &[max.clone(), tiny.clone()],
        Value::Option(None),
        None,
    );
    check("quantity::at_most", &[tiny, max], Value::Bool(true), None);
    let text = largest_text();
    let mut expected = text.clone();
    expected.push(0xa5);
    check(
        "quantity::write_decimal",
        &[scaled.clone(), bytes(&[0xa5; 156])],
        some(size(155)),
        Some(bytes(&expected)),
    );
    check(
        "quantity::write_decimal",
        &[scaled.clone(), bytes(&[0xa5; 154])],
        Value::Option(None),
        Some(bytes(&[0xa5; 154])),
    );
    check(
        "quantity::parse_decimal",
        &[bytes(&text), size(0), size(155)],
        some(scaled),
        None,
    );
    for (name, (count, held)) in results {
        println!("{name} matched {count} calls ({held} checks held)");
    }
}
