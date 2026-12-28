# S1 obligation comparison

This package compares the independent Ukehi and Lean observations described
in the [S1 audit](../../lean/audit/S1/real_goals.md). It hashes the original
Core bytes, checks function and declaration order, and counts complete
matches separately from refusals. Extra lemma laws have their own IDs
and cannot replace production obligations.

Build Kamotsu from the same source tree. Run the six positive fixtures and
38 mutations without Lean or a Rust observer from the repository root.

```sh
export KAMOTSU="$PWD/target/release/kamotsu"
pkg=$(mktemp -d)
cp -R formal/native/s1_goals/src formal/native/s1_goals/Kamotsu.toml "$pkg/"
"$KAMOTSU" --package "$pkg" build
driver="$pkg/target/debug/s1_goals"
"$driver" --controls formal/native/s1_goals/controls.json
```

The [fixtures](controls.json) pair each original input with its full report
or an accepted release verdict. A negative case is a list of JSON path and
replacement pairs. Each case starts from the original input. Missing paths
and edits that leave the target unchanged fail the test.

With the observations from an acceptance run, check a single package.

```sh
dir=/tmp/s1-acceptance/inputs
"$driver" --declarations transfer "$dir/transfer.json" "$dir/transfer.ukehi" \
    "$dir/transfer.json.lean-observation"
```

Use --compare for observations without declaration questions. The --release
operation takes a package name, a Ukehi transcript and a Windows Ofuda.
It compares identities and order. The matching release verifier handles
certificate replay.

The transfer controls operate on compact Core with sorted keys. Use
--print-control with no-io, not-literal or wrong-slot and a transfer Core
file. Use --check-control with the baseline comparison report for transfer
and the Lean observation of the changed file. The baseline must pass and
the changed console call must fail both static checking and generation.
