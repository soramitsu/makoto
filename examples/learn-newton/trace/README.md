# Learn a polynomial from a trace

Call `trace::infer` with consecutive observations starting at count zero.
The caller chooses how many final points to reserve. The learner chooses
the degree using only the preceding points. It needs no coefficients or
update rule from a teacher.

```makoto
let samples = [0i128, 1, 4, 9, 16, 25];
let mut coeff = [0i128; 4];
let mut work = [0i128; 4];
let found = trace::infer(&samples, 2, &mut coeff, &mut work);
// Some(3), with coeff = [0, 1, 2, 0].
if let Some(w) = found {
    let next = basis::scalar(&coeff[0..w], 6, &mut work);
    // Some(36)
}
```

With four training points the learner constructs the leading forward
differences of `[0, 1, 4, 9]`. Dropping trailing zeros
leaves a prefix of width three, so
the polynomial is `0 + C(n,1) + 2 C(n,2) = n²`. Both 16 and 25 must
agree before this model is accepted. Changing either reserved point
yields `None`.

## What is checked

The [contract](src/trace.spec.mkt) proves that a successful table explains
**every supplied observation** under [Newton evaluation](../src/basis.spec.mkt).
It also proves every coefficient above the reported prefix is zero, and
the last retained coefficient is nonzero unless the width is one. Constants
and the zero polynomial both use one slot. The width minus one gives the
degree for nonzero polynomials.

Further counts are extrapolations. For example, a teacher can agree with
all six values above and return 37 at count six. For an all-count result
against a known update rule, use the [base package](../README.md) with
its initial value and difference coefficients.

For T training points and H held-out points, supply a coefficient slice
of **exactly T** slots and a work slice of **at least T** slots. Slice
larger coefficient buffers at the call site. Both T and H must be positive.
Treat both buffers as scratch on failure. Signed 128-bit difference
overflow, insufficient space, an invalid split or a mismatch returns
`None`. If an intermediate full row overflows, the learner rechecks the
observations using only the differences each scalar needs. A necessary
overflow still rejects the fit.

For a case where fallback matters, take M = `i128::MAX` and pass
`[M, 0, 0, M]` with one reserved point. The width is three with
coefficients `[M, -M, M]`. The last output is M, but its next first
difference would be 2M. A scalar query can stop before that addition.

The in-place difference table costs O(T²) operations. Full replay takes
O((T + H) T). If the scalar fallback runs, the worst-case replay cost is
O((T + H)² T). The learner uses only the two caller-owned buffers and
constant extra space. The [benchmark](bench/src/main.mkt) shows how to
retain the inferred prefix for repeated queries.

## Reproduce

With Makoto 0.2 tools on the path, run from the repository root.

```sh
set -e
out="$(mktemp -d)"
pkg=examples/learn-newton
lib="$out/newton"
t="$lib/trace"
b="$t/bench"
mkdir -p "$b"
cp -R "$pkg/Kamotsu.toml" "$pkg/src" "$lib/"
cp -R "$pkg/trace/Kamotsu.toml" "$pkg/trace/src" "$t/"
cp -R "$pkg/trace/bench/Kamotsu.toml" "$pkg/trace/bench/src" "$b/"
kamotsu --package "$t" prove --native-proofs --report "$out/proofs.json"
kamotsu --package "$t" test --native --sanitize
kamotsu --package "$b" build --release --native-proofs --unreviewed
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/Kotowari.toml"
bin="$b/target/release/tracebench"
kamotsu --package "$b" verify --policy "$out/Kotowari.toml" --unreviewed "$bin.ofuda" "$bin"
"$bin" > "$out/timings.txt"
cat "$out/timings.txt"
```

The library and benchmark replayed 569 and 639 obligations respectively,
including dependencies. All 52 tests and examples agreed with the
interpreter across checked, ASan and TSan native builds. The locked
release reproduced the executable and Ofuda byte for byte, and an
independent verification replayed all 639 goals.

Deleting the check on the result of `replay` in
`infer` left the agreement postcondition open (K0201). These are local
S0 builds using the trusted native backend without specification approval.

## Native measurements

The benchmark checks the inferred width, rejects a changed final point,
and compares all eight future predictions with direct powers before
timing. Each pair uses the same pseudorandom sequence and verifies
matching checksums. Both sides use the scalar evaluator on the learned
prefix. The refit side also reruns inference before each prediction.

The table reports median batch times on macOS arm64 over 16 pairs.
Each side ran first eight times.

| Function | Train | Held out | Forecast counts | Calls per side | Refit ms | Reuse ms | Reuse faster |
| --- | ---: | ---: | --- | ---: | ---: | ---: | ---: |
| n² | 8 | 2 | 10–17 | 131,072 | 166.5 | 59 | 14/16 |
| n⁵ | 16 | 4 | 20–27 | 65,536 | 300.5 | 97.5 | 16/16 |
| n⁵ | 64 | 4 | 68–75 | 16,384 | 732 | 41.5 | 16/16 |

Reuse was faster in 46 of 48 pairs. CPU contention was substantial.
For example, the last row's reuse batches ranged from 18 to 216 ms.
These measurements capture the cost of repeated fitting and validation.
They do not compare prediction with direct exponentiation.
