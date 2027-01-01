# Makoto runtime measurements

These measurements cover separate workloads in the self-hosted toolchain, standard library and experimental ARM64 backend. The largest gains depend on the shape of the input. No single application workload was specified.

## Fixed batches

The comparison used macOS on Apple silicon, Apple Clang 21 and the same saved Makoto seed for both builds. The original sources came from `1ded942be`. The seed executable's SHA-256 was `85f811932b1237c5d89301e92cb0337391e170c72274ca13f54387408e17d3e9`. The Learn batches used `toolchain/build-tool.sh` at `-O2`, with the same supporting modules on both sides. The ARM64 case timed the generated native program. Each row shows medians of five runs per build, alternating which build went first.

| Workload | User CPU before → after | Elapsed before → after | CPU cycles before → after | Cycle reduction factor |
| --- | ---: | ---: | ---: | ---: |
| 512 root predictions, 4,096-vertex ring, four channels, eight hops | 1.36 → 0.02 s | 50.03 → 2.29 s | 3,086 → 56 million | 54.9× |
| 131,072 random reads of a position-only stream, 70,000 rows | 0.92 → 0.02 s | 39.56 → 1.62 s | 2,110 → 55 million | 38.4× |
| Depth-two boosted fitting, 4,096 rows, 16 byte features | 0.08 → 0.02 s | 2.94 → 2.00 s | 193 → 67 million | 2.9× |
| 32,768 pairs of dynamic fills, 4,096 bytes and 4,099 words | 0.76 → 0.04 s | 29.46 → 1.57 s | 1,709 → 104 million | 16.4× |

Other processes heavily loaded the host. Elapsed times include substantial scheduling delays and the process timer rounds CPU times to 0.01 s. Cycle ratios use the unrounded medians. The corresponding median retired instruction counts fell by factors of 68.4, 37.3, 2.2 and 18.7. All measured runs matched on output, diagnostics and exit status.

### Learn

[The batch driver](../toolchain/learn/runtime_bench.mkt) checks each predicted byte and prints checksums for the ring and stream. It prints every word of the three fitted model snapshots. Run from the repository root with a self-hosted seed. Use the same driver, toolchain and dependencies on both sides. To reproduce the comparison on the original checkout, copy the driver into it first.

```sh
set -eu
work=$(mktemp -d)
seed=$PWD/target/toolchain/makoto-seed
l=toolchain/learn
sh toolchain/build-tool.sh "$seed" "$l/runtime_bench.mkt" "$work/bench" \
    --tests "$work/tests" -- "$l/hidden_graph/data" "$l/hidden_graph/network" \
    "$l/sequence/decoder" "$l/stream/rows" "$l/extrema/heap" \
    "$l/general/model" "$l/general/tree" "$l/general/boosted"
"$work/tests"
for input in g s t; do
    printf '%s' "$input" | /usr/bin/time -l -o "$work/$input.time" \
        "$work/bench" > "$work/$input.out" 2> "$work/$input.err"
    test ! -s "$work/$input.err"
    cat "$work/$input.time"
done
```

* **Graph prediction** validates the entire graph, then gathers incoming edges within the root's radius in a bounded workspace. An oversized neighborhood falls back to full propagation. The all-vertex path skips the gather. In the existing two-hop ring workload, 501 paired observations gave 182 → 29 µs for one root and 421 → 412 µs for all vertices. When all 4,096 edges entered the same root, the extra work before falling back cost 3–5% in two runs. The tests included 640 differential graphs and a sanitizer run.
* **Stream access** skips transitions only when no active coefficient reads the preceding row. The initial marker still has its own value. Bulk decoding also recognizes longer cycles at aligned boundaries. The stream suite compared single and bulk generation and checked both report formats.
* **Tree fitting** uses counts and exact sums on columns spanning at most 256 integer values, for nodes with at least 32 rows. The wider fallback still sorts, and the selected column retains its row-number tie order. All 360 published searches matched. On a separate eight-feature workload, both boosted depths together took 68.5 → 26.0 ms of median process CPU for byte inputs and 97 → 100 ms for wide inputs.

### Native ARM64

[The fill benchmark](../toolchain/native/tests/repeat_bench.mkt) reads three positions per array, including the last. The generated code initializes a prefix, copies it in nonoverlapping blocks and handles the tail. The measured object grew from 1,455 to 1,711 bytes. [The regression](../toolchain/native/tests/programs/repeats.mkt) checks every element around block boundaries. Tests also covered bounds faults, overflow, unsupported arrays, the maximum length, and the combined and split backends. Only the macOS ARM64 target was exercised.

```sh
set -eu
work=$(mktemp -d)
seed=$PWD/target/toolchain/makoto-seed
sh toolchain/native/build.sh native "$seed" "$work/tools"
sh toolchain/native/build.sh runtime "$seed" "$work/tools"
sh toolchain/native/build.sh program "$work/tools" toolchain/native/tests/repeat_bench.mkt "$work/repeat"
/usr/bin/time -l "$work/repeat"
```

The expected checksum is `1832609762778932385`.

## Additional workloads

* **Interpreter reads** retain an immutable reference for a full slice and copy only on mutation. On 4,096 calls reading the two endpoints of a 65,535-element array, median process CPU time over seven runs fell from 884 to 11 ms. A full specification subrange fell from 878 to 12 ms. Ordinary borrows stayed at 13 ms, and a partial executable slice still took about 880 ms. The benchmark checked output, diagnostics, status and step counts. Other checks covered nested values, an empty reserved vector, writeback with spare capacity, allocation failure and invalid bounds.
* **Recursive specifications** can share part of an array while evaluating a proposition. A subrange uses one descriptor if its length is at least 16 and at least half the backing length rounded down. Mutation materializes the visible range. A view can keep nested values outside its range alive. On 250 calls to the 1,500-element ledger in [the contract cases](../toolchain/interp/cases/contracts.txt), median user CPU fell from 1.20 to 0.18 s and peak resident memory from 39.0 to 3.9 MB. Three alternating pairs used 2,561 → 397 million cycles and took 20.26 → 2.91 s elapsed. This isolates the additional improvement over the full-slice change. All 260 requests per run matched, including the original depth refusal. The combined interpreter passed 1,865 stored requests, 85,240 operator comparisons and 2,277,120 byte-operator comparisons.
* **Module dependencies** are gathered in one pass over the front end's map. A focused test with 4,096 modules in a ring and eight unrelated records per module used 690 → 15.5 million median cycles over five runs. This includes building the input map and checking cycle order. The comparison used the map routines with a reduced environment. The two algorithms returned identical ordered cycles on all 65,536 four-vertex directed graphs.
* **File copies** now initialize the 32 KiB scratch buffer with `byte_buffer::zeroed`. This avoids checking the entire initialized prefix after each byte. For a 4 KiB file, five paired whole-process samples after warmup used 69.2 → 9.59 million median cycles in the seed build and 68.6 → 10.5 million in the checked build. Retired instructions fell about 15×. Timing only `copy_new` gave 311 → 2.54 ms and 446 → 1.84 ms over seven pairs. These elapsed times were highly sensitive to host load. Across both builds, 160 copies including warmups matched the source bytes, length and independent SHA-256. Controls covered malformed and stale snapshots, collisions, size limits and allocation failure. The checked compiler could not compile an array-valued example, so the timed builds exercised two negative examples directly. The final seed build also passed with the original examples and contracts. This measurement covers the explicitly linked copy operation. The frozen package table does not include these modules.
* **Registry processing** parses versions once, merge-sorts entries and compares the two sorted indexes without a fresh list search per version. For 2,048 chronological versions, median CPU time fell from 273 to 35 ms for indexing and from 785 to 79 ms for a diff. With one release per package, indexing stayed at 36 ms and diff fell from 311 to 81 ms. All 65 comparisons matched, including 19 refusals. The [fixture generator](../toolchain/sources/tests/registry.mkt) documents the chronological, permuted and many-package inputs. The [source tests](../toolchain/sources/check.sh) exercise ordering and error precedence.

### Whole front end

These measurements include parsing, checking and comparing the expected result. The installed seed rejected an open-ended slice in the unchanged front-end test runner. Both runners used the same pinned snapshot from the shared checkout at `1afe4be28`. The decompressed C source matched SHA-256 `eb42cef470e64f91c24ef6af32dcc2dec1eb462f87abc1f44204b3b8f15273eb`. The table shows medians of 16 alternating samples per runner at `-O2`. Module counts exclude the root.

| Workload | CPU before → after | Elapsed before → after | Change in retired instructions |
| --- | ---: | ---: | ---: |
| 4,096 modules, 511 dependencies | 420 → 50 ms | 6,865 → 845 ms | −62.8% |
| 2,048 modules in a chain | 160 → 40 ms | 2,310 → 395 ms | −35.4% |
| 2,048 modules in a cycle | 150 → 30 ms | 2,320 → 380 ms | −43.2% |
| 64 chains of eight modules | 20 → 30 ms | 175 → 240 ms | +0.6% |
| 64 cycles of eight modules | 10 → 10 ms | 415 → 335 ms | +0.8% |

Short runs are especially sensitive to scheduling delays and timer resolution. Both runners passed the unit tests, 2,323 case checks and three damaged-file controls. Core output, diagnostics and status matched across 196 generated packages, including 104 cycle refusals.

## Scope

These checks used Makoto sources and existing build scripts. They did not replace the qualified compiler, regenerate the embedded standard library or change release evidence. The experimental native backend is separate from the C bootstrap. The measurements apply to the listed workloads.

The survey also identified repeated scans in reference ownership lookup, large checkpoint comparisons and standard byte searches, plus bit-at-a-time short division in the embedded magnitude runtime. No timings or improvements are claimed for those paths. Changing the embedded runtime or standard library requires a separately qualified snapshot.
