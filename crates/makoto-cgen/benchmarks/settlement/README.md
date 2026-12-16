# Payment multiplication width

This control tests a single implementation error. Multiply two unsigned
64-bit inputs and return the full 128-bit product. The correct versions widen
both inputs before multiplication. The changed versions move the cast after
the multiplication. The boundary input is the maximum unsigned 64-bit value
for both arguments. The exact answer is
`340282366920938463426481119284349108225`.

Run these commands from the repository root on macOS or Linux. The script
works in temporary directories and needs the local Rust toolchain.

```sh
cargo build --locked --release -p kamotsu
python3 crates/makoto-cgen/benchmarks/settlement/run.py
```

The [Makoto source](../../../../examples/0.2/settlement/src/main.mkt) declares
the mathematical product as a postcondition. Its arithmetic policy requires
the intermediate result to fit the chosen type on every permitted input. The
[Rust function](control.rs) has the same input and output types and receives
the numbers at runtime. The control uses `rustc -O` with both explicit
overflow-check settings. Each Rust binary also computes `42 × 3` as a sanity
check.

## Observed on Apple ARM64 on 2026-12-12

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
