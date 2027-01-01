# S1 obligation comparison

This package compares the independent Ukehi and Lean observations described
in the [S1 audit](../../lean/audit/S1/real_goals.md). It hashes the original
Core bytes, checks function and declaration order, and counts complete
matches separately from refusals. Extra lemma laws have their own IDs
and cannot replace production obligations.

Run `sh formal/native/s1_goals/test.sh` to exercise the original comparisons
and the [body selection](src/subset.mkt). The latter matches the Core slots
and counts from `DataSubsetProbe.lean` with the Ukehi body table. It projects
the selected function goals in release order and checks that order against
the independently matched IDs. Gate, Files and TLS have scalar certificates.
The Echo selection needs a separate validity proof and Crypto selects no bodies.

```sh
"$driver" --subset gate gate.line gate.ukehi matched-ids.json
```

Here `gate.line` contains the complete Gate line from the probe. The last
argument is the JSON array from the `matched_ids` field of the full
comparison. The [S1 subset job](../../lean/audit/S1/real_goals.md#selected-bodies-in-the-original-core)
also checks each release and detects changes to the inputs during replay.

Build Kamotsu from the same source tree. Run the six positive fixtures and
38 mutations without Lean or a Rust observer from the repository root.

```sh
export KAMOTSU="$PWD/target/makoto/bin/kamotsu"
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

The [Gate bounds replay](../../lean/audit/S1/real_goals.md#the-two-gate-bounds)
runs `--draw-controls CORE UKEHI OFUDA PRELUDE RELEASED`. The checker binds
both ordered draw goals to the exact source statements, the prelude, the
Core and the release context. The command also requires rejection of seven
mutations. Use `--draw` for just the two digests. The launcher compiles
[the import closure](draw.plan), runs leanchecker on each module and audits
[the named theorems and their assumptions](draw.lean.in). The shell test
uses independent jq and shasum fixtures and needs no Windows artifacts.

For all five Windows services, `--statements NAME CORE UKEHI EXACT OFUDA PRELUDE`
recomputes each statement identity using the regenerated definitions. The
result is the ordered Ukehi array with a `raw` statement on each row.
`--statement-controls` takes one additional file of selected IDs and
checks the six context changes and one altered conclusion per selected
statement. Unknown or duplicate selections fail. Certificate identity
and evidence bytes are checked separately.

## Service statements

`--statements NAME CORE UKEHI STATEMENTS OFUDA PRELUDE` binds the original
Core, ordered declaration table, definitions and every exact claim to
the Windows release. `--statement-controls` adds a JSON file of selected
IDs. It checks six changes to the context and one changed type per ID.
`--statement-inventory UKEHI STATEMENTS` supplies the separate
[receipt checker](../../lean/audit/NativeProof/receipt_identity/README.md)
with the original declarations and proof statements. The
[archive reader](../s1_contracts/README.md) supplies the evidence bytes.
