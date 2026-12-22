# Learn an integer polynomial from a trace

The [Newton library](src/basis.mkt) takes consecutive states starting at
count zero and fits an integer polynomial in the binomial basis. The width
of the caller's coefficient slice determines the maximum degree for that
call. The library has no fixed degree limit.

For adjacent predictions, [advance a single difference table](window/README.md)
across the whole output slice. For multiple input variables, [fit a grid
of mixed differences](../learn-multivariate/README.md).

For example, the trace `[0, 1, 32, 243, 1024, 3125]` gives the six leading
forward differences `[0, 1, 30, 150, 240, 120]`. They represent

```text
f(n) = C(n,1) + 30 C(n,2) + 150 C(n,3) + 240 C(n,4) + 120 C(n,5) = n⁵
```

The teacher starts at zero. Its increment polynomial has coefficients
`[1, 30, 150, 240, 120]` in the same basis. The next state at count six
is `7776`. A client depending on package `newton` can compute it as follows.

```makoto
fn sixth() -> Option<i128> {
    let delta = [1i128, 30, 150, 240, 120];
    let samples = [0i128, 1, 32, 243, 1024, 3125];
    let mut coeff = [0i128; 6];
    let mut work = [0i128; 6];
    let ok = basis::discover(0, &delta, &samples, &mut coeff, &mut work);
    if !ok { return None; }
    basis::certified(0, &delta, &coeff, 6, &mut work)
}
```

With observations alone, use the [trace-only fitter](trace/README.md)
to discover the effective degree and check it against a held-out suffix.
The [source analyzer](../learn-loop-infer/series/README.md) can also
insert the table invariant into a supported Makoto loop.

## What acceptance proves

- `discover` forms the difference triangle in place from the first
  `coeff.len()` samples. This step sees only the trace. It needs
  `coeff.len() == delta.len() + 1`, equal coefficient and workspace
  lengths, and at least that many samples. It checks the candidate against
  the teacher and replays **every** observation, including any extra rows.
- `proves` checks the initial state and compares the tail of the coefficients
  to the increment polynomial. Pascal's identity gives
  `C(n+1,k) - C(n,k) = C(n,k-1)` for positive k. The [induction proof](src/basis.proof.mkt)
  shows that this shift gives the teacher's increment for every natural
  count. The argument is independent of the sample range and table width.
- `certified` checks the rule and returns a scalar. Its [contract](src/basis.spec.mkt)
  proves that every `Some(v)` equals the teacher's mathematical recurrence.
  Use `scalar` with an already checked rule when the teacher stays fixed.

`predict` writes the whole difference table at the requested count. It
requires a workspace of the same length as the coefficients for success.
`advance` takes one more step in place, starting from a table known to
represent the given count. `scalar` computes only the requested value.
It skips columns past the query count, trims high zero coefficients and
shrinks the active row each step. This can avoid overflow in differences
which would never reach the output. Supplying a full-width workspace
always covers the storage requirement. A constant needs no scratch
space for `scalar`.

## Limits and failure modes

The teacher must specify an initial state and a polynomial update. Samples
alone cannot determine behavior on unseen inputs. All executable arithmetic
uses signed `i128` for values and `usize` for counts and indices. The proof
uses mathematical integers. Invalid dimensions, inconsistent observations,
an invalid certificate or a required intermediate outside the signed range
cause discovery to return `false` or evaluation to return `None`. A final
value might fit even when an intermediate does not. Treat mutable buffers
as scratch on failure and only keep coefficients from a successful fit.

For width w and m rows, fitting takes O(w²) operations and replay takes
O(mw) at most. Full-state evaluation takes O(w + nw) operations for n
steps. Scalar evaluation may still take that many operations. It does
not allocate and does not recurse at runtime. Trace width and step count
remain subject to available storage and time.

## Reproduce from the repository root

Use Makoto 0.2 tools on the path. These commands keep generated locks,
certificates and the local verifier policy in a disposable directory.

```sh
set -e
out="$(mktemp -d)"
pkg=examples/learn-newton
lib="$out/lib"
b="$lib/bench"
mkdir -p "$b"
cp -R "$pkg/Kamotsu.toml" "$pkg/src" "$lib/"
cp -R "$pkg/bench/Kamotsu.toml" "$pkg/bench/src" "$b/"
kamotsu --package "$lib" prove --native-proofs --report "$out/proofs.json"
kamotsu --package "$lib" test --native --sanitize
kamotsu --package "$b" build --release --native-proofs --unreviewed
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/Kotowari.toml"
bin="$b/target/release/newtonbench"
kamotsu --package "$b" verify --policy "$out/Kotowari.toml" --unreviewed "$bin.ofuda" "$bin"
"$bin" > "$out/timings.txt"
cat "$out/timings.txt"
```

The unreviewed build exercises local verification at the trusted native
backend's S0 stage. It carries no specification approval. In the measured
snapshot the checker accepted all 436 library obligations, and the 37 tests
and examples agreed between the interpreter and sanitized native execution.
The benchmark package verified all 543 obligations, and its locked build
reproduced the executable and Ofuda byte for byte.

For negative controls, change a disposable copy of the library and run
`kamotsu check` in it. The checker rejected each of these mutations separately.

- Remove the call to `proves` from the acceptance condition in `discover`.
- Return `true` in place of the final call to `replay`.
- Replace `add(work[i], b)` in `prefix_step` with `add(work[i], 0)`.
- Remove the positive-overflow guard in `add`.

## Native measurements

The [benchmark](bench/src/main.mkt) learns the rule from w samples, verifies
every coefficient and compares certified predictions at counts w and w+1
with an independent formula. It checks every timed count before timing.
Each pair uses the same sequence of queries and checksums for both paths.
The table gives separate median batch times for the 16 pairs on macOS
arm64. Each method runs first eight times. The last column counts pairs
in which the scalar path took less time.

| Shape | Width | Counts | Calls per side | Baseline | Baseline ms | Scalar ms | Scalar wins |
| --- | ---: | --- | ---: | --- | ---: | ---: | ---: |
| Dense | 32 | 16–23 | 32,768 | Refit and evaluate | 479 | 76.5 | 16/16 |
| Dense | 32 | 16–23 | 32,768 | Full state | 106 | 66 | 13/16 |
| Dense | 64 | 56–63 | 4,096 | Full state | 133.5 | 41 | 11/16 |
| Dense | 256 | 64–71 | 4,096 | Full state | 262 | 53 | 16/16 |
| Dense | 512 | 96–103 | 2,048 | Full state | 519.5 | 79 | 16/16 |
| Padded quadratic | 32 | 128–135 | 16,384 | Full state | 227 | 39 | 16/16 |

The dense rules have coefficients `[8, 2, 1, -1, 1, -1, ...]`, so their
degree is exactly w−1. The padded quadratic is `n²` with trailing zeros.
The refit baseline repeats discovery and replay before each scalar call.
The other baselines use `predict` to materialize the full state, which is
useful for continued stepping. The scalar path reuses the fitted rule and
computes only the answer.

These are local timings with visible CPU contention. For instance, the
dense 64-column scalar batches ranged from 15 to 249 ms. Recheck the
workload on your own machine before choosing between the two APIs.
