# Native execution of integer masks

These small programs measure the effect of the C backend on integer code.
Each uses a runtime seed and prints a checksum. The runner first invokes
`makotoc emit-c --release` for each source with both compilers, including
proof replay. It builds the resulting C with the same host compiler and
`-std=c11 -O3`. Only execution is timed, including process startup and I/O.

- [Product](product.mkt) evaluates a product of two linear polynomials in
  the Boolean ring where `z*z = z`. At `z = 1`, the expanded expression
  reduces to `(a ^ b) & (c ^ d)`.
- [Masks](masks.mkt) combines equivalent polynomial expansions, carry
  propagation and rotations on packed 64-bit words.
- [Wide](wide.mkt) combines cancellation and carry propagation on 128-bit
  words using the 0.2 toolchain.
- [Map](map.mkt) complements each element before mixing a 65,535-word
  array in place. It adapts the [Norito map](../../../../examples/norito/benchmark/map.mkt)
  to exercise the native map kernel and its platform-specific scheduling.

Run from the repository root with Python 3 and a C11 compiler. The first
argument is a baseline executable. The second is the candidate. Set `revision`
to the commit of the baseline. The recorded measurement compared `ffb144d`,
whose compiler was written in Rust.

```sh
baseline=$(mktemp -d)
git archive "$revision" | tar -x -C "$baseline"
for tree in "$baseline" "$PWD"; do
    (cd "$tree" && sh toolchain/bootstrap.sh --snapshot &&
        sh toolchain/driver/build.sh target/toolchain/makoto-seed target/makoto)
done
python3 crates/makoto-cgen/benchmarks/boolean/run.py \
    "$baseline/target/makoto/bin/makotoc" target/makoto/bin/makotoc \
    > target/boolean-benchmarks.json
```

The default run warms up each pair once and measures 20 pairs, alternating
the order with a new seed per pair. A checksum mismatch fails the run.
The JSON includes individual timings in milliseconds, medians and the ratio
of baseline median to candidate median. Products, masks and wide use
29,360,129 loop iterations each. The map processes 29,359,680 elements
across 448 passes. Actual gains depend on CPU, scheduling and optimizations
already performed by the C compiler.

## Example measurement

Apple M2 Ultra, Apple Clang 21.0.0, 20 measured pairs against `ffb144d`.
All paired outputs matched. Both 64-bit masks and the array map finished
faster in every measured pair. The other two cases were within 1% of the
baseline in median time.

| Workload | Baseline median | Optimized median | Speedup |
| --- | ---: | ---: | ---: |
| 64-bit masks | 101.30 ms | 72.32 ms | 1.40× |
| In-place array map | 81.82 ms | 65.89 ms | 1.24× |
| Polynomial product | 39.80 ms | 40.01 ms | 0.99× |
| 128-bit masks | 66.90 ms | 67.06 ms | 1.00× |

These measurements apply to the four programs here. A change to emitted C
can leave the final machine instructions unchanged.
