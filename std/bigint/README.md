# Arbitrary-precision integer functions

Makoto 0.2 packages can import `std::bigint` without a manifest dependency.
The types `BigInt` and `BigUint` and their operators are part of the
language. This module adds the functions that need a loop or a proof.

```makoto
use std::bigint;

fn main() uses io {
    match bigint::parse(b"340282366920938463463374607431768211456") {
        Some(n) => {
            print_bigint(bigint::pow(n as BigInt, 3));
            println();
        }
        None => print_str("not a number"),
    }
}
```

| Function | Result |
| --- | --- |
| `abs(x)` | The magnitude of a `BigInt`, as a `BigUint` |
| `min(a, b)`, `max(a, b)` | The smaller or larger `BigInt` |
| `pow(base, exponent)` | The exact power for a `u32` exponent, by repeated squaring. `pow(0, 0)` is 1. |
| `parse(text)` | The number that ASCII decimal digits spell. `None` for empty text or any other byte, including a sign or a space. |
| `to_decimal(n)` | The decimal digits of a `BigUint` without leading zeros. `Err(AllocError)` if the text cannot be allocated. |

Only `to_decimal` uses the `alloc` capability. For a signed value, write `-`
first when it is negative and then the digits of `abs(x)`. To send a number
straight to standard output, use the built-in `print_bigint` or
`print_biguint`.

`parse` and `to_decimal` handle one digit at a time, so their time grows with
the square of the length. The interpreter also evaluates the loop invariants.
Use a native build to convert numbers with thousands of digits.

## Contracts

The [specification](src/bigint.spec.mkt) defines `power`, `decimal` and
`canonical` on mathematical integers and byte sequences. `parse` returns
`Some(n)` exactly when the text is a nonempty digit string that spells `n`.
`to_decimal` returns text in canonical form that spells its argument, so
parsing it gives the argument back.

```sh
kamotsu --package std/bigint proof-coverage
kamotsu --package std/bigint test --native --sanitize
```

On Apple ARM64 the package replayed 194 of 194 obligations under
`makoto-linear/4`, with no assumptions.
