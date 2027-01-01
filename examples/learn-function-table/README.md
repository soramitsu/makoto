# Learn a table of terminal graph states

[Generate a temporary package](fixture/src/main.mkt) from the [graph duration
example](../learn-function-graph/README.md). It keeps the same graph
encoder and repeating decoder. The new teacher stops before emitting a
byte `a` when this Makoto expression is true.

```makoto
((a *% 73u8) % 17u8) == 0u8
```

The first multiplication wraps to a byte. For example, 7 maps to 255,
which is divisible by 17, so the output is empty. For 8 the product
wraps to 72 and the teacher emits one copy of 8 per available step.

The training file gives one self-loop per possible pooled byte and a
budget of two steps each. Sixteen executions stop immediately. The
other 240 emit two bytes, which teaches the update to copy the current
byte. The limit hides the decision at position two for all 240 runs.

The bounded search for a compact stopping program falls back to a
sorted table of 16 terminal states. Each entry in
`model.function.tree.stops` records the full position, current row
and context. For example, the entry for 7 is
`{"index":0,"row":[7],"context":[7]}`. Missing keys continue.
This example covers every possible starting byte. On less complete
training sets that default can miss previously unseen stops.

As a negative control, the driver first requests
[`--output-length generalize`](../../docs/learn.md#learn-a-stop-rule-for-unseen-states).
The symbolic search cannot express this wrapping membership rule within
its current budget. The driver checks that this request fails without
writing a package, then fits the terminal table with
`--output-length function`.

## Run the benchmark

Run from the repository root with a POSIX shell, Clang and `jq`. Use a
[local Makoto 0.2 build](../../docs/learn.md#try-an-example) or run
[`sh toolchain/package.sh`](../../toolchain/package.sh) and unpack the host
archive from `target/packages`. Put its `bin` directory first on `PATH` so
`kamotsu` and `makotoc` come from the same installation.

On Windows use Git Bash with Clang and LLD. The launcher selects the
checkout's Windows compiler adapter for the timing program.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
pkg=examples/learn-function-table
out="$(mktemp -d)"
"$pkg/benchmark.sh" --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/table.json"
```

The [Makoto driver](bench/src/main.mkt) links the fitted library in a
temporary package. The [launcher](bench/run.sh) runs the compiler commands
and uses jq to normalize the fit and package its metadata with the results.
The [oracle](bench/src/validation.mkt) independently computes the stop set by
inverting multiplication. Since 73 times −7 is −511, the inverse of 73
modulo 256 is −7. Multiply the 16 possible multiples of 17 by −7 and
reduce modulo 256 to recover the keys. The driver checks every entry,
the default, the learned transition, and the selection of the fastest
verified candidate from raw timings.

The finite proof and its replay compare 8,874 bytes on 352 held-out
graph and budget combinations with successful allocation. This proof
covers only that domain. Separate native checks compare both compiled
functions with the independent oracle on all 65,536 sender pairs,
1,792 single-byte budget cases and eight invalid inputs. The report
contains 16 randomized timing pairs for each of eight workloads,
including a budget of 65,537 steps.

The timer includes generation and copying each result. The driver checks
each length during the batch and compares every byte after the timer stops.
Four warmup pairs precede the measured pairs. Pass `--trials 2` for a smoke
test. The accepted range is 2 through 65,536 in even increments.
The process timings include two invocations of a small Makoto clock reader.
The graph timings read `os_steady_ns()` directly in the release executable.

## Avoid repeated lookups

For an identity transition, every proposed row equals the seed.
The optimized candidate groups keys by row and context and selects
the first matching position, clipped to the caller's limit. A missing
key means the entire budget is available. The standard decoder tests
the full key at each position. Each candidate has to pass the same
finite check before timing.

## Inspect the generated Makoto

Use the same shell variables to retain the teacher and fitted package.
The Makoto generator runs from the repository root. From another working
directory, pass the path to `examples/learn-function-graph` as a second
argument. The destination must be new. The generator reads at most 1 MiB
per source file and rejects larger files before creating the destination.

```sh
exe=
case $(uname -s) in
    MINGW*|MSYS*|CYGWIN*)
        exe=.exe
        export MAKOTO_LEARN_WINDOWS_CC="$(cygpath -m "$PWD/toolchain/host/windows/cc")" ;;
esac
mkdir "$out/fixture"
cp -R "$pkg/fixture/src" "$pkg/fixture/Kamotsu.toml" "$out/fixture/"
"$tools/kamotsu" --package "$out/fixture" build
"$out/fixture/target/debug/graph_fixture$exe" "$out/teacher"
"$tools/kamotsu" --package "$out/teacher" learn \
    --item flow::incoming --as flow::amounts --architecture gnn \
    --hops 1 --hidden-width 1 --inputs "$out/teacher/inputs.json" \
    --output-length function --max-error 0 --selection native \
    --prove-equivalent "$out/teacher/domain.json" --out "$out/fitted"
"$tools/kamotsu" --package "$out/fitted" learn --check-equivalence
cat "$out/fitted/src/flow.mkt"
```
