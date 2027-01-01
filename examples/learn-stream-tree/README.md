# Generate a stream of alternating tree totals

The [teacher](src/tree.mkt) adds the supply and demand of all nodes
and clips each total to 255. The first pair is `[supply, demand]`.
Each subsequent pair swaps the preceding two values. The number of
pairs comes from the final `steps: usize` argument.

A root with readings `[2, 4]` and a child with `[3, 8]` produces
`[[5, 12], [12, 5], [5, 12]]` for three steps. A leaf with zero supply
and demand 9 produces `[[0, 9], [9, 0]]` for two steps. Zero steps always
produce an empty vector. A successful call stores the complete stream
in a `Vec<[u8; 2]>`. Allocation failure returns an empty vector.

For a length learned directly from the tree without a step argument,
see the [weighted clock](../learn-stream-count/README.md).

## Fit the swap and check its proof

Run from the repository root with the Makoto 0.2 toolchain, Clang and `jq`.

Use `kamotsu` and `makotoc` from the same [installation](../../README.md#build-from-source).
For a [local build](../../docs/learn.md#try-an-example), put its `bin` directory
first on `PATH`.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
pkg=examples/learn-stream-tree
out="$(mktemp -d)"
"$tools/kamotsu" --package "$pkg" learn \
    --item tree::labels --as tree::both --architecture fold \
    --hidden-width 2 --inputs "$pkg/inputs.json" \
    --output-length stream --max-error 0 --selection native \
    --prove-equivalent all --out "$out/fitted"
"$tools/kamotsu" --package "$out/fitted" learn --check-equivalence
"$tools/kamotsu" --package "$out/fitted" test --native
cat "$out/fitted/learn.json"
```

Each [training input](inputs.json) contains a tree and a step count.

```json
{"tree":{"supply":0,"demand":130,"left":null,"right":null},"steps":3}
```

The 16 cases produce 1,859 pairs, with requests ranging from zero to
1,025 steps. The fitted `model.count` selects the step count with scale
1 and bias 0. The two hidden channels store the subtree totals. Both
heads in `model.decoder.transition` read the **same previous row**.
The first selects its second byte and the second selects its first
byte. This preserves both channels even when they differ.

## What the proof covers

The [contract](src/tree.spec.mkt) permits an empty result or a result
whose length equals `steps`. The all-input proof checks equivalence to
the teacher on every well-typed tree and step count with matching
allocation outcomes. The helper in the teacher narrows the supply sum
when `a <= 255`, while the generated helper tests `a > 255` and exchanges
the two branches. The teacher also handles demand sums below, equal to
and above 255 in distinct branches. The generated helper needs only
one test. The `core-control-v1` checker compares the outcomes of these
different branch structures across distinct executable Core digests.
The comparison includes the recursive calls and the output loop.

To check a finite domain, replace `--prove-equivalent all` with
`--prove-equivalent "$pkg/domain.json"` and use a fresh output directory.
The [domain](domain.json) includes all ordered binary trees with one or
two nodes, both readings independently chosen from `[0, 130]`, and step
counts 0, 1 and 257. The four leaves and 32 two-node trees give 108
inputs, 107 absent from training. The interpreter compares the lengths,
order and contents of 9,288 pairs under successful allocation. This
proof only covers the enumerated inputs.

## Native benchmarks

```sh
sh "$pkg/benchmark.sh" --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/tree.json"
sh "$pkg/benchmark.sh" --all-inputs --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/tree-all.json"
```

The [driver](benchmark.sh) checks three steps for all 65,536 possible
leaves, exercising the swap and the return to the starting pair. Eight
timed workloads include 172 trees, from single leaves producing 131,073
pairs to zigzag chains of depth 262,144 producing 65,536 pairs. Both
functions also run on a 64 KiB worker stack. The independent calculation
uses full-precision totals and emits each pair according to row parity.

The [Makoto validator](../learn-fold/bench/src/validation.mkt) checks
the row count, swap rule and proof scope. The launcher also verifies
native selection and replays the proof. Reports preserve 16 randomized
timing pairs per workload, including allocation, length checks, copying
and freeing the result. Ratios above one favor the fitted implementation.
See also the [graph stream](../learn-stream-graph/README.md).
