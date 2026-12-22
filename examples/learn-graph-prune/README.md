# Compute graph intensity and occupancy in one pass

[The optimized readout](src/prune.mkt) sums nonnegative sender features
in a wide accumulator and marks each destination that receives at least
one positive contribution. A second message to that destination still
counts toward intensity, but it cannot increase occupancy twice.
A graph with two senders of 200 and 90 targeting the same node yields
`[255,1]`. With distinct targets the result is `[255,2]`.

Counting occupied destinations as edges arrive avoids a second pass
across potentially thousands of empty nodes. Once there are 255
occupied destinations, total intensity is at least 255 too. Remaining
features can be skipped. The [proof](src/prune.proof.mkt) still requires
validating **every remaining endpoint**. Saturated intensity alone
does not permit skipping occupancy updates.

`prune::readout` accepts 1 to 4,096 nodes, at most 4,096 edges and
matching source and destination lists. The [contracts](src/prune.spec.mkt)
prove validity and both byte totals for all inputs. `prune::graph` emits
repeated pairs with length `min(steps, 263 + 3*intensity + 2*active)`.
Invalid input, zero budget or reservation refusal produce an empty
vector with zero capacity. The length and individual append operations
have source proofs. The benchmark checks complete pair contents
against a separate oracle. The readout proof is relative to its
mathematical specification. Equivalence to the previous executable
Core is outside that claim.

## Reproduce

Use Makoto 0.2 tools from the repository root. The benchmark imports
the [previous graph implementation](../learn-verified-fusion/src/model.mkt)
as its baseline.

```sh
set -e
out="$(mktemp -d)"
for name in learn-graph-prune learn-verified-fusion; do
    mkdir "$out/$name"
    cp -R "examples/$name/Kamotsu.toml" "examples/$name/src" "$out/$name/"
done
lib="$out/learn-graph-prune"
b="$lib/bench"
mkdir "$b"
cp -R examples/learn-graph-prune/bench/Kamotsu.toml examples/learn-graph-prune/bench/src "$b/"
kamotsu --package "$lib" check
kamotsu --package "$lib" test --native
kamotsu --package "$lib" proof-coverage --report "$out/coverage.json"
bin="$b/target/release/prunebench"
printf '%s\n' '[capabilities]' 'allow = ["io", "time", "alloc"]' > "$b/Kotowari.toml"
kamotsu --package "$b" build --release --native-proofs --unreviewed
kamotsu --package "$b" verify --policy "$b/Kotowari.toml" --unreviewed "$bin.ofuda" "$bin"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
"$bin" > "$out/timings.txt"
cat "$out/timings.txt"
```

The [benchmark](bench/src/main.mkt) checks 131,072 two-sender states
and compares owned results on sparse, dense, colliding, all-zero and
malformed graphs. Use the median of the 16 paired `base_ms / pruned_ms`
ratios per shape. Speedups depend on the number and placement of edges.

Change `if b == 255` to `if a >= 255` in `stream` to test the proof.
The precondition of `enough_sites` must fail.
