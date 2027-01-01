# Running the Learn benchmarks

Build the tools from this checkout. The installed compiler carries a snapshot
of the standard library, so an older build can lack the benchmark modules.

```sh
sh toolchain/bootstrap.sh --snapshot
sh toolchain/driver/build.sh target/toolchain/makoto-seed target/makoto
export PATH="$PWD/target/makoto/bin:$PATH"
tools/bench/check.sh
tools/bench/binary64/check.sh
examples/learn/benchmark.sh --trials 2 --report /tmp/learn.json
```

Use each launcher's `--help` for its supported modes. The
[full suite](../../docs/learn.md#run-the-native-benchmarks) uses a POSIX
shell, jq and Clang. The common regression check also uses shasum. All
builds run in temporary packages. Host and compiler metadata and raw
paired samples are included in the timing reports. A two-pair run checks
the workflow. Use the defaults and a quiet host for measurements.

## How the checks fit together

* The [launcher functions](run.sh) run the requested toolchain, compare
  untouched source files and contracts, replay equivalence when requested
  and stage a separate driver build.
* The [Makoto helper](src/main.mkt) reads the monotonic clock, generates a
  balanced trial order, checks both columns of raw samples and computes
  medians and paired speedups. The [ranking library](ranking/src/selection.mkt)
  rechecks the measurements used during fitting and requires the first
  minimum to win. Its input is valid compact JSON produced by jq.
* The [scalar](../../examples/learn/bench/src/main.mkt),
  [vector and graph](../../examples/learn-graph/bench/src/main.mkt),
  [tree](../../examples/learn-fold/bench/src/main.mkt) and
  [sequence and reduction](../../examples/learn-sequence-graph/bench/src/main.mkt)
  workloads generate reproducible inputs and independent reference answers.
  C adapters call the compiled functions and check complete buffers outside
  the timed sections.
* The photometry example has a [Makoto driver](../../examples/learn-general/bench/src/main.mkt)
  that compares originals and learned functions with independent formulas on
  every input and times both. It needs only the self-hosted tools.
* The geometry, conic and radial examples use a
  [separate launcher](../../toolchain/learn/plane/compare.sh) that needs only
  the self-hosted tools. It checks all byte pairs and measures no times.
* The [stopping-function driver](../../examples/learn-function-table/bench/src/main.mkt)
  calls the freshly fitted Makoto functions directly and times them with
  `os_steady_ns()`.

Two groups use other host libraries. The
[scaling drivers](../../examples/learn-minimize/scaling/README.md) need the
COCO solver bindings and Rust. The
[release verifier](../../formal/native/README.md) needs the independent
Python and Lean machine checks. Neither is part of the Learn timing loop.

## Reusable APIs

[Decimal parsing](../../std/decimal.spec.mkt) accepts unsigned ASCII digits
and rejects overflow. [MT19937](../../std/mt19937.spec.mkt) accepts
single-word seeds or arrays of 32-bit limbs, least significant first,
for reproducible integer draws and Fisher–Yates shuffling.
[Paired statistics](../../std/bench.spec.mkt)
take alternating exact and learned nanosecond counts. The
[JSON validator](../../std/json_text.spec.mkt) checks syntax and UTF-8,
preserving the original number tokens for the [JSON walker](../../std/json.spec.mkt).
[SHA-256](../../std/sha256.spec.mkt) binds reports to inputs.
[Byte comparison](../../std/bytes.spec.mkt) works on slices, including
empty ones. [Binary input](../../std/binary_io.spec.mkt) consumes up to
eight little-endian bytes from standard input. [Slice decoders](../../std/little_endian.spec.mkt)
load four or eight bytes at a given offset and return zero on short input.
The [CSV reader](../../std/csv.spec.mkt), [bounded decimal converter](../../std/float_parse.spec.mkt)
and [finite binary64 arithmetic](../../std/binary64.spec.mkt) support the
optimizer archives. The arithmetic operates on the original bit patterns
with nearest-even rounding. The source proofs establish the declared
contracts. Known answers, independent replays and archive comparisons
separately check the observed behavior. The [binary64 regression](binary64/check.sh)
compares five operations on 100,256 pairs with a digest from independent
hardware double arithmetic, including signed zero, subnormals and overflow.
