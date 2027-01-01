# Learning a channel conversion and a search index

This Makoto 0.1 library starts with two exact functions and two wrappers that call
them. A learner fits an integer divisor for each wrapper and writes a new
checked source package. The original functions remain available for comparison
and fallback. Applications run ordinary Makoto code with no training step.

## Inspect the generated functions

Run these commands from the repository root. The [Makoto learner](../../toolchain/learn/general/learn.sh)
fits both functions with the [self-hosted tools](../../toolchain/README.md)
and a C11 compiler. The example uses jq to pass the review digest from
the channel fit to the lookup fit.

```sh
sh toolchain/bootstrap.sh --snapshot
out="$(mktemp -d)"
sh toolchain/learn/general/learn.sh examples/learn \
  --item tone::exact --as tone::preview --max-error 1 \
  --package-review --compare --out "$out/tone"

pin=$(jq -er .review_digest "$out/tone/learn.json")
sh toolchain/learn/general/learn.sh "$out/tone" \
  --item search::binary_search --as search::lookup --keys examples/learn/keys.json \
  --optimize latency --expect-review "$pin" --out "$out/both"
cat "$out/both/src/tone.mkt" "$out/both/src/search.mkt"
cat "$out/tone/learn.json" "$out/both/learn.json"
```

Each output directory must be new. The second command reads the first output,
so the final library contains both fitted functions. The two `learn.json` files
describe their respective fits. The first `output_sources` equals the
second `input_sources`. Both have the same `review_digest` because the
sealed specifications and policy stayed the same. This checks continuity
across the two edits. A reviewer can also provide a trusted pin separately.

## Use your own functions

Start with an editable standalone package without dependencies, a source pin
or a generator. Use `--item` for a total, pure reference function
with a contract. For a numeric fit, omit `--as` to add a function
with the suffix `_learned` to the output package. To choose a name, pass
`--as` with a fresh name in the same module. To specify the contract
yourself, use the name of a second checked function with the same signature.
For [labeled examples](../../docs/learn.md#learn-from-input-and-output-examples)
you can start directly from a JSON file without a reference function.

These two examples use specialized models. See the
[learning guide](../../docs/learn.md) for automatic selection across affine
models, decision trees and ReLU networks, including record and array inputs.

* **`--max-error N --architecture scale`** accepts `fn(u16) -> u8` with no preconditions and an
  absolute error limit. This is the default for this signature. The learner executes the teacher on every
  input, fits `floor(x / d)` for `256 <= d <= 65535`, then compares the actual
  candidate with all 65,536 teacher outputs. Among feasible divisors the
  fitter prefers powers of two, then less total absolute error, then smaller
  divisors. A budget of zero asks for exact agreement within this family.
* **`--keys FILE`** accepts `fn(&[u32], u32) -> Option<usize>` with matching
  preconditions and postconditions. Supply a JSON array of 1 to 65,535 sorted
  unsigned 32-bit keys, up to 1 MiB. Each unique key labels its zero-based
  position in the full table. The fitter chooses the smallest positive `u32`
  divisor that maximizes correct predictions. At least one prediction must
  succeed. Name both existing public functions in the same library module
  with `--item` and `--as`. The teacher must implement the search directly.
  Use the sortedness predicate and membership clauses from
  [search.spec.mkt](src/search.spec.mkt). The learner compares the exact
  index and checks membership on the first 32 entries (or the entire
  shorter slice), querying each distinct key there plus zero and `u32::MAX`.

`--optimize latency` is the default and uses the preferences above. Both
commands propose one candidate in these specialized modes. Add
`--architecture auto` to the channel command to compare the other families.
The Makoto learner runs the finished conversion on all 65,536 inputs with
contract checks. Lookup selection is static. Both commands run the
package tests and companion examples before publishing the output.
If a fit is impossible or a check fails, nothing is published.
The numeric budget is an additional check. Any stronger postcondition you
wrote still applies.

Paths passed to `--keys` and `--out` are relative to the working directory.
The [lookup report](../../docs/learn.md#learn-a-lookup-on-sorted-keys)
records the digest of the key file, divisor, full-table hit count and
probe counts. The probes cover a finite sample. For proof replay,
interpreter step counts and paired native timings, follow the
[training command instructions](../../docs/learn.md#learn-a-lookup-on-sorted-keys).
That command records the checked candidate in a `makoto.learn.v1` report.

## What these examples learn

**Channel conversion.** The [contract](src/tone.spec.mkt) requires `exact` to
round each 16-bit channel to the nearest 8-bit level. `preview` may differ by
one level. Integer division by 256 satisfies this bound. For input 129 the
exact result is 1 and the preview is 0. A caller needing exact rounding should
continue using `exact`.

**Search.** The [contract](src/search.spec.mkt) requires a matching index or
absence for any sorted slice of `u32` keys. The [training table](keys.json)
makes 1,000 the unique divisor predicting every rank. At rank zero the key
999 requires a divisor greater than 999. At rank one the key 1,000 requires
a divisor at most 1,000. The candidate checks the predicted index, key and
neighbors. Any miss, out-of-range index or duplicate goes to the original
[binary search](src/search.mkt). The contract permits any matching
duplicate. The benchmark also checks that the teacher's choice is preserved
when the predicted position falls on either end of a duplicate run.

## Check the learners

```sh
sh toolchain/learn/general/check.sh target/toolchain
```

## Measure native throughput

The separate legacy benchmark requires jq, Clang and matching Kamotsu
and Makotoc executables on macOS or Linux. Set `tools` to the directory
containing those executables and use the `out` directory above.

```sh
examples/learn/benchmark.sh \
  --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
  --report "$out/timings.json"
```

[The benchmark](benchmark.sh) learns both functions with `kamotsu` in temporary
directories, checks the manifest and contracts for changes and runs the
native tests. In separate copies it requires the checker to reject a preview
divisor of 260 and a lookup that always reports absence. It compiles both
sides together from `makotoc emit-c --library --release` and [batch loops](bench.c)
using Clang at `-O3`. This is a stage S0 source check and a native experiment.
The proofs do not cover the C harness, machine code or timings.

* The channel batch repeats the complete input domain 16 times. Each of the
  65,536 input values is checked against an independent rounding formula.
* Each search batch runs 32,768 queries on a separate 65,535-key table with
  one random key per interval. Regular intervals span 1,000 units. The
  shifted case uses 1,100. Absent queries use a reserved gap after each key.
  The all-hit case favors direct prediction. When all keys miss, each lookup
  pays for prediction and fallback.

The harness checks each output batch outside the timer. It discards four
warmup pairs, then measures 40 pairs with balanced, shuffled execution order.
Use `--trials 4` for a quick smoke test. Each row reports median nanoseconds
per item for each side, the median of the paired exact/learned time ratios,
and how often the learned function was faster. A ratio below one means a
slowdown. Timings include the native call and any fallback. They exclude
fitting, proof replay, compilation and input preparation. The script measures
each `learn` invocation separately, including startup, proof replay, tests and
publication. Those one-time costs depend on the local proof cache. The optional
JSON report includes both fit reports, command times, the host and Clang
version, and raw batch times in exact/learned order. In `first_side`, zero
indicates exact ran first.
