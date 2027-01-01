# Payment multiplication width

This control tests a single implementation error. Multiply two unsigned
64-bit inputs and return the full 128-bit product. The correct versions widen
both inputs before multiplication. The changed versions move the cast after
the multiplication. The boundary input is the maximum unsigned 64-bit value
for both arguments. The exact answer is
`340282366920938463426481119284349108225`.

## Runtime control

Run from the repository root on macOS or Linux with Python 3 and a C11
compiler. The [bootstrap](../../../../toolchain/README.md#start-without-rust)
is needed only once. Pass `--seed PATH` to the driver to use an existing
Makoto seed executable instead.

```sh
PATH=/usr/bin:/bin sh toolchain/bootstrap.sh --snapshot
python3 crates/makoto-cgen/benchmarks/settlement/run.py
```

The [Makoto control](control.mkt) takes both factors at runtime. The
driver compiles it once in a temporary directory and checks the exact
decimal output using Python's arbitrary-precision integers. Each mode
must produce `126` for `42 × 3` before the boundary test.

The control accepts `UNIT_PRICE QUANTITY [--narrow] [--wrapping]`.
Both inputs are unsigned decimal values with an optional leading plus,
up to 4,096 bytes each. Invalid input, out-of-range values and unexpected
flags return status 2 before multiplication.

| Control flags | Multiplication | Result for two maximum inputs |
| --- | --- | --- |
| None | Checked `u128` | Exact product |
| `--wrapping` | Wrapping `u128` | Exact product |
| `--narrow` | Checked `u64` | Runtime check fails with exit status 101 and no result |
| `--narrow --wrapping` | Wrapping `u64` | `1` |

## Separate source proof check

The [settlement source](../../../../examples/0.2/settlement/src/main.mkt) declares
the mathematical product as a postcondition. Its arithmetic policy requires
the intermediate result to fit the chosen type on every permitted input.
The runtime control alone does not check that contract.

For compatibility testing with an existing Kamotsu executable, add
`--tool PATH` to the driver command. This also checks and runs a disposable
copy of the example, then moves the cast after multiplication. The
changed source must leave the overflow obligation open (`K0201`) and
fail both check (`K0208`) and release (`K0301`) without publishing a release.

## Historical comparison on Apple ARM64 on 2026-12-12

Makoto build `1c00b529` and rustc 1.97.1 produced the exact product with
widened inputs. For the changed expression `(unit_price * quantity) as u128`,
the observed outcomes were

| Tool and setting | Before execution | At the boundary input |
| --- | --- | --- |
| Makoto 0.2, `makoto-linear/4` | The overflow obligation stayed open. Both check and release failed. | No executable was published. |
| Rust `-O -C overflow-checks=yes` | Compiled | Panicked during multiplication. |
| Rust `-O -C overflow-checks=no` | Compiled | Returned `1`. |

This comparison measures when the tools detect an arithmetic mistake in
these functions. Rust callers can use checked operations, tests, or separate
verification tools. The control provides no comparison of application-wide
security, side channels or the correctness of either compiler.
