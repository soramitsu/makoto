# See what the compiler did

For measured changes to the self-hosted tools and compiled workloads,
see [Makoto runtime measurements](../toolchain/maintainer/benchmarks/README.md).
The comparison includes the input sizes, timing commands and cases where
the full application saw little change.

Add `--explain-performance` to a checked or release build. Keep your usual
review, lock and proof options.

```sh
kamotsu build --explain-performance
kamotsu build --release --explain-performance
kamotsu --message-format json build --release --explain-performance
```

The report has two parts. First, find a function by its Makoto name and
source location. Then look for its name in the compiler's decisions.

* **Source hints and potential copies.** An `inline(always)` or loop unroll
  request is a hint for a release build. A line such as
  `16 bytes, by-value argument at src/main.mkt:9:5` means that a call
  passes an array worth 16 bytes. The compiler can remove that copy.
  Reports cover reads, assignments, by-value arguments and returns of
  arrays of integers or booleans in Core before optimization. One source
  expression can create several Core operations. The sizes describe one
  visit to each site. Loop counts and arrays inside larger values are
  outside that estimate.
* **Native observations.** Stack sizes are in bytes for one emitted
  function at a time, excluding any calls it makes. Generated wrappers
  have their own labels. Compiler decisions count recorded inlining,
  vectorization and unrolling events. For example, `main::first inlined
  into main::main (1)` means the compiler reported one inline operation.
  A missing frame alone tells you very little. Unused functions can
  disappear too. Only recognized symbols and successful remarks appear.

On arm64 macOS the report runs Apple Clang once more in a temporary
directory. Kamotsu checks that the generated C matches the build by digest,
then requests stack usage and optimization records. The extra object is
discarded without linking. The program never runs during reporting.
Ordinary builds skip this work. The report leaves the executable, Ofuda
and proof requirements unchanged. To measure runtime, time the program
on representative inputs.

Libraries and targets without native reporting provide the source section
only. A failed diagnostic compile leaves the completed build available
and gives the reason in the report.

## JSON

Each successful package build with the flag emits one `performance`
record. It includes `package`, `mode` (`checked` or `release`), `functions`,
`compiler_status` and `compiler`. Each function has a `name`, `location`,
generated `symbol`, `inline_requested`, `unroll_requests` and
`array_copies` with `location`, `operation` and `bytes` per site.

`compiler` is null when native observations are unavailable. Otherwise
it contains `frames` ordered by decreasing size (`function`, `symbol`,
`bytes`, `storage`), `inlined_into` counts by callee and caller, and
`optimizations` counts by function and compiler remark name.
