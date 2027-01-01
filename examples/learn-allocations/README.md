# Compare allocation failures, including a failed retry

The two [functions](src/retry.mkt) keep the first vertex value and
ignore the edges of a valid graph. One requests eight slots and the
other requests one. Each retries once on failure. The result on two
failures is `Err(AllocError)`, distinct from `Ok([])`.

## Check and replay

Run from the repository root with Clang and `jq`.
Use `kamotsu` and `makotoc` from the same [Makoto 0.2 installation](../../README.md#build-from-source).
For a [local build](../../docs/learn.md#try-an-example), put its `bin` directory first on `PATH`.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
pkg=examples/learn-allocations
out="$(mktemp -d)"
"$tools/kamotsu" --package "$pkg" learn --compare \
    --item retry::bulk --as retry::small \
    --prove-equivalent "$pkg/domain.json" --out "$out/checked"
"$tools/kamotsu" --package "$out/checked" learn --check-equivalence
cat "$out/checked/learn.json"
```

The [domain](domain.json) requests `"allocation": "all"` for 88 graphs.
There are four one-vertex labels with two edge choices each, plus
sixteen two-vertex labelings with five choices each. Both functions
start at the beginning of the same stream of allocator answers on
each input. The checker counts only actual allocation attempts.

| Failed attempts, zero based | Result | Paths |
| --- | --- | ---: |
| None | First vertex | 88 |
| 0 | First vertex after retry | 88 |
| 0 and 1 | Allocation error | 88 |

A successful first attempt never uses a second answer. The proof
compares return tags and rows on all 264 reachable paths. It excludes
spare capacity, allocation counts and the allocator state left for a
caller. It makes no claim about physical memory pressure on a host
where different request sizes may succeed or fail independently.

## Run the native failure benchmark

```sh
sh "$pkg/benchmark.sh" --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/retry.json"
```

The [driver](benchmark.sh) repeats the comparison and replay, checks
the package examples natively, then compiles release C with a local
[allocator hook](failure.h). The [harness](bench.c) checks the return
tag, attempt count and vector layout for each call. It compares all
256 possible first bytes per schedule, with 16 randomized timing pairs
per workload. Timings include injection, checks and freeing the result.
