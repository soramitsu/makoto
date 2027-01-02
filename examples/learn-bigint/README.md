# Learn and minimize a function beyond 128 bits

This walkthrough learns an approximation of a `BigInt` function, checks it
on new inputs and searches for the lowest output. Every number stays an
exact integer. Work on a copy, starting from the repository root.

## Evaluate the original with the self-hosted tools

After [bootstrapping](../../toolchain/README.md#start-without-rust), run
these commands from the repository root. The [evaluator](../../toolchain/learn/evaluate/README.md)
checks the locked library and uses its named constants directly.

```bash
sh toolchain/learn/general/learn.sh examples/learn-bigint --evaluate \
    --item cost::calculate --input '["0","0"]'
sh toolchain/learn/general/learn.sh examples/learn-bigint --evaluate \
    --item cost::distance --input '"1606938044258990275541962092341162602522202993782792835301393"'
```

The second call returns zero. These are measurements. The rest of the
walkthrough uses a separate Kamotsu source build for exact fitting,
proofs and the package review report.

```sh
inspect="$PWD/examples/learn-minimize/inspect.sh"
work="$(mktemp -d)"
cp -R examples/learn-bigint "$work/bigcost"
cd "$work"
```

## 1. Write the objective

[`cost::calculate`](src/cost.mkt) has two `BigInt` inputs. It is a rounded
bowl around `(2^200 + 17, -(2^128 + 7))`. A remainder adds noise of up to
about a billion.

```makoto
fn calculate(x: BigInt, y: BigInt) -> BigInt {
    let a = x - CENTER_SIGNED;
    let b = y + FLOOR;
    a * a + b * b + (a * b) / 2 + ((x % 1000003) * (y % 1000033)) % 1000000007
}
```

A private function needs no contract. A `pub fn` also needs an entry in the
[specification](src/cost.spec.mkt) with a postcondition and examples.

## 2. Learn it directly

Kamotsu picks the inputs and calls the function itself.

```sh
kamotsu --package bigcost learn --item cost::calculate \
    --max-error 4000000000 --out learned
```

```text
cost::calculate → cost::calculate_learned using a polynomial model of degree 2
Training: 0 of 256 inputs exact, maximum error 973870004, total error 44170202985.
Holdout: 0 of 64 inputs exact, maximum error 979007895, total error 15221849911.
Proved for every input of the declared types: the result equals the generated formula (16 obligations).
Error bound against cost::calculate: not established. The errors above are measurements. ...
```

The outputs have about 400 bits, so an error of 30 bits is small. The proof
says what the generated code computes. The distance to the original is only
measured, and an untested input could be further off.

Without `--max-error` the model has to match every observation. Here the
command exits with status 1 and leaves the destination untouched. The
K0603 message reports a maximum error of 973558433 on 347 inputs and
suggests `--max-error 973870003`. Rerunning with that budget fits a
piecewise model with two formulas. The suggested budget covers the
earlier rounds of the search as well as the final observations.

`learned/` is a complete package. `learned/learn.json` records the model, the
measurements and the digests of both sources.

## 3. Learn from example data

If you only have measurements, put them in a file. Quote large integers.
[`observations.json`](observations.json) holds 24 rows of
`FLOOR + 3 * |x - CENTER|`. The library's `cost::loss` instead computes
`FLOOR + |x + CENTER|`.

```sh
kamotsu learn --examples bigcost/observations.json --out from-data
```

The result is `model::predict`, which matches the 20 training rows and the 4
rows held back for validation.

## 4. Evaluate the learned function on new inputs

```sh
kamotsu --package learned learn --evaluate --item cost::calculate_learned \
    --input '["0","0"]'
```

The original works the same way with `--package bigcost` and
`--item cost::calculate`.

## 5. Compare both functions

```sh
printf '%s\n' '[["0","0"], ["340282366920938463463374607431768211456","-5"]]' > new.json
kamotsu --package bigcost learn --evaluate --item cost::calculate \
    --as cost::calculate_learned --model learned --inputs new.json
```

This prints both outputs and the exact error for each row. The errors are
6963720 and 6978850. Add `--max-error N` to exit with status 1 if any error
is larger. Put `--message-format json` before `learn` for JSON output.

## 6. Minimize without known bounds

```sh
kamotsu --package bigcost learn --item cost::calculate --minimize \
    --at-most 0 --probes 256
```

```text
Best measured cost::calculate output -865597889 at [1606938044258990275541962092341162602522202993782792835301392, -340282366920938463463374607431768211463] after 11 evaluations (target).
Target of at most 0 met.
```

If you omit `--at-most`, the search uses all 256 calls and finds -985883140,
27 steps away in `y` and 268 in `x`. The noise has many local minima, so a
lower output may exist. The search never claims otherwise.

To limit an input, use `--bounds '[[0,null],[null,null]]'`.

## 7. Use the learned function as a guide

The package from step 2 contains both functions. The search evaluates the
cheap one first and calls the original for the inputs it proposes.

```sh
kamotsu --package learned learn --item cost::calculate --minimize \
    --guide cost::calculate_learned --at-most 0 --probes 256
```

```text
Best measured cost::calculate output -866143090 at [1606938044258990275541962092341162602522202993782792835301393, -340282366920938463463374607431768211463] after 2 evaluations (target).
Evaluated the guide cost::calculate_learned 1024 times. Inputs it proposed: 1, of which improved the result: 1.
```

That is 2 calls instead of 11, but step 2 already called the original 320
times. A guide pays off when the approximation exists anyway, for example
from recorded data or for several searches with different thresholds. See
[the measurements](../../docs/learn-minimize.md#is-it-worth-fitting-a-guide).

## 8. Save and resume

```sh
kamotsu --package bigcost learn --item cost::calculate --minimize \
    --probes 8 --save run.json
sh "$inspect" run.json
kamotsu --package bigcost learn --item cost::calculate --minimize \
    --at-most 0 --probes 40 --resume run.json --save run.json
```

The Makoto inspector lists every measured input, its output and the best
result. The resumed search needs 3 more calls. One of them measures the
saved best input again to confirm that the file belongs to this function.

## Two objectives with a known minimum

The package also has public functions with contracts. The formulas reveal
the exact minima, which makes them useful for checking an installation. With
`CENTER = 2^200 + 17` and `FLOOR = 2^128 + 7`:

| Function | Best input | Lowest output | Calls |
| --- | --- | --- | --- |
| `cost::distance` | `CENTER` | `0` | 3 |
| `cost::loss` | `-CENTER` | `FLOOR` | 3 |

```sh
kamotsu --package bigcost learn --item cost::distance \
    --minimize --probes 32 --at-most 0
kamotsu --package bigcost learn --item cost::loss \
    --minimize --probes 32 --at-most 340282366920938463463374607431768211463
kamotsu --package bigcost test --native
```

`distance` takes a `BigUint`, so its search only expands upwards from zero.
Its specification states two branches, each with the condition that keeps the
unsigned subtraction in range.

The [search guide](../../docs/learn-minimize.md#arbitrary-precision-inputs-and-costs)
describes the strategy and its limits. [Learn with integers of any
size](../../docs/learn.md#learn-with-integers-of-any-size) covers the models
and what is proved about them.
