# Unsigned 256-bit integers

Makoto 0.2 packages can import `std::uint` without a manifest dependency
or any capabilities. `U256` is a copyable record with two public `u128`
words. Its value is `hi × 2^128 + lo`. Every pair of words is valid.
Use the module functions for arithmetic and ordinary `==` for equality.

```makoto
use std::uint;

fn main() -> u8 {
    let x: uint::U256 = uint::from_u128(u128::MAX);
    let sum = uint::checked_add(x, uint::ONE);
    let scaled = uint::mul_div(u128::MAX, 2, 2);
    match sum {
        Some(n) => {
            if n.hi == 1 && n.lo == 0 && scaled == Some(u128::MAX) { 0 } else { 1 }
        }
        None => 2,
    }
}
```

Adding one carries into the high word. The multiplication also exceeds
`u128::MAX`, but the quotient fits because division uses the full product.

## Operations

| Function or constant | Result |
| --- | --- |
| `ZERO`, `ONE`, `MAX` | 0, 1 and 2²⁵⁶ − 1 |
| `from_u128(x)`, `to_u128(x)` | Exact widening and checked narrowing. Narrowing returns `None` when `x.hi != 0`. |
| `lt(a, b)` | Unsigned less-than comparison |
| `checked_add`, `checked_sub`, `checked_mul` | `Some(value)` for an exact result in range, otherwise `None` |
| `wrapping_add`, `wrapping_sub`, `wrapping_mul` | Low 256 bits of the result |
| `overflowing_add`, `overflowing_sub`, `overflowing_mul` | Wrapped result and a Boolean indicating overflow or underflow |
| `widening_mul(a, b)` | Exact `U256` product of two `u128` inputs |
| `widening_mul_u256(a, b)` | Exact 512-bit product of two `U256` inputs, as a (high, low) pair |
| `checked_div(a, d)`, `checked_rem(a, d)` | Quotient rounded down, and its remainder. `None` only when `d` is zero. |
| `checked_div_rem(a, d)` | Both results of one division, as a (quotient, remainder) pair |
| `checked_div_u128(a, d)`, `checked_rem_u128(a, d)` | The same for a `u128` divisor, returning `Option<u128>` |
| `mul_div(a, b, d)` | Compute ⌊a × b / d⌋ for three `u128` inputs. Returns `Option<u128>`. |
| `mul_div_u256(a, b, d)` | Compute ⌊a × b / d⌋ for three `U256` inputs through the 512-bit product. Returns `Option<U256>`. |
| `bitand`, `bitor`, `bitxor`, `bitnot` | Bitwise operations across both words |
| `shl(x, n)`, `shr(x, n)` | Logical shifts by a `u32` count. Counts of 256 or more return zero. |
| `to_le_bytes`, `from_le_bytes`, `to_be_bytes`, `from_be_bytes` | Convert to and from exactly 32 bytes in the selected order |

Every division returns `None` for a zero divisor. `checked_div_u128`,
`mul_div` and `mul_div_u256` also return `None` when the quotient does not
fit the result type. For instance, `mul_div(17, 3, 5)` returns `Some(10)`.

Division uses machine instructions when the operands fit one word or the
divisor is below 2⁶⁴, which covers decimal scales such as 10¹⁸. A larger
divisor needs binary long division, with 128 steps for each quotient word,
unless it already exceeds the dividend.

## Reasoning about values

`value(x)` is the integer a `U256` represents and `pow2(n)` is 2ⁿ. The
division and wide-product contracts are stated on these integers. The other
arithmetic contracts give both words, and public lemmas relate them to the
integers:

| Lemma | Establishes |
| --- | --- |
| `sum_value`, `sum_overflow` | The words of a sum, and overflow exactly when a + b ≥ 2²⁵⁶ |
| `difference_value`, `difference_underflow` | The words of a difference, and underflow exactly when a < b |
| `product_value`, `product_overflow` | The words of a product, and overflow exactly when a × b ≥ 2²⁵⁶ |
| `word_product_value` | `widening_mul` is a × b |
| `less_value`, `value_bound` | `lt` compares integers, and every value lies in 0..2²⁵⁶ |
| `euclid`, `euclid_unique` | a = (a / d) × d + a % d with 0 ≤ a % d < d, and only one such pair |

```makoto
fn share(total: uint::U256, people: uint::U256) -> (uint::U256, uint::U256)
    requires uint::value(people) > 0
    ensures uint::value(result.0) * uint::value(people) + uint::value(result.1) == uint::value(total)
{
    match uint::checked_div_rem(total, people) {
        Some(v) => {
            proof { uint::euclid(uint::value(total), uint::value(people)); }
            v
        }
        None => (uint::ZERO, uint::ZERO),
    }
}
```

## Verification

The [contracts and examples](src/uint.spec.mkt) specify the integer results
of division and wide products, both words of the other arithmetic, the
overflow decisions and each output byte. The [implementation](src/uint.mkt)
uses 64-bit digits for multiplication so each partial product and its
carries fit in a 128-bit word. The [proofs](src/uint.proof.mkt) derive the
integer meaning of those digits and of every long-division step. The native
checker verifies them in the standalone package and when the module is
imported. Shifts, bitwise operations and byte conversions are specified on
bits and bytes, without an integer lemma.

The [qualification notes](../../docs/native-proof-tasks.md#unsigned-256-bit-integers)
include reproduction commands, independent arithmetic checks and the scope
of the proofs. Operations, including division, can branch on operand
values. There is no constant-time guarantee.
