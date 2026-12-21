// Evaluate the BDD itself on every assignment of two byte inputs. Both
// result and overflow bits are checked against exact i128 arithmetic.
#[test]
fn checked_byte_operators_match_the_entire_signed_and_unsigned_domains() {
    use super::{bdd::Bdd, word::Word};
    use crate::{BinOp::*, IntTy, LocalId, Ty};
    for ty in [IntTy::U8, IntTy::I8] {
        let mut b = Bdd::default();
        let x = Word::input(&mut b, LocalId(0), &Ty::Int(ty)).unwrap();
        let y = Word::input(&mut b, LocalId(1), &Ty::Int(ty)).unwrap();
        for op in [Add, Sub, Lt, Le, Gt, Ge, Eq, Ne] {
            let (word, fault) = x.clone().binary(&mut b, op, y.clone()).unwrap();
            for a in ty.min()..=ty.max() {
                for c in ty.min()..=ty.max() {
                    let inputs = [a as u8, c as u8];
                    let value = match op {
                        Add => a + c,
                        Sub => a - c,
                        Lt => i128::from(a < c),
                        Le => i128::from(a <= c),
                        Gt => i128::from(a > c),
                        Ge => i128::from(a >= c),
                        Eq => i128::from(a == c),
                        Ne => i128::from(a != c),
                        _ => unreachable!(),
                    };
                    let actual = word
                        .bits
                        .iter()
                        .rev()
                        .fold(0usize, |v, &id| 2 * v + b.evaluate(id, &inputs));
                    assert_eq!(actual, (value as u8) as usize);
                    assert_eq!(b.evaluate(fault, &inputs) != 0, !ty.contains(value));
                }
            }
        }
    }
}
