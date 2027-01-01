# OpenLoans, OpenBoxes and Combined examples

The [Makoto driver](src/main.mkt) selects source fixtures, renders Lean
sample modules and prepares proof and ownership controls. The shared
[release host](host.sh) stages the tools and archive directories and
calls the separate statement and receipt readers. The [archive
reader](src/release.mkt) measures the complete payload, binds each
obligation to its inventory row, and checks the artifact and Core
digests. The [release controls](src/actions.mkt) check the pinned
tools, interpreter transcript, refusal codes and exact failed goals.
The release verifier remains responsible for authenticating witnesses.

Run the focused checks from the repository root with `jq`, `shasum`
and a Kamotsu built from this checkout. The default builds the package
in a disposable directory. Set `KAMOTSU` to select that compiler or
`S1_OPEN_DRIVER` to reuse an absolute path to the built executable.

```sh
sh formal/lean/audit/S1/open_cases/check.sh
sh formal/lean/audit/S1/loan_cases/check.sh
```

The expected digests come from the original independent renderers.
The checks cover the 17 source paths and receipt counts, 24 Lean modules
with synthetic witnesses, 23 false goals and 10 invalid ownership edits.
They also require refusals for changed release counts, missing source
spans, malformed evidence identifiers and unpaired edits. The production
controls add one damaged receipt in each of six packages. Additional
fixtures exercise archive completeness, the four LoanCounter controls,
producer identity and ordered diagnostics.

The second command checks the [shared assumption and dependency
audits](../loan_cases/src/stages.mkt) and the [supplementary
census](../loan_cases/src/census.mkt). Set `S1_LOAN_DRIVER` to reuse a
matching `s1_loan_cases` executable. The four open-program stages
exercise 27 required and excluded dependency lists. The census compares
the core, Ofuda and all 121 evidence files for 11 synthetic packages and
checks their expected VM verdicts. The [ownership driver](../../../../native/s1_counter_proof)
checks the package and module sets. Its [host](../combined.sh) enumerates
directories and invokes Lean for a fresh replay.

To build and verify a release of the driver itself, keep the compiler
fixed throughout the following commands. Use an absolute path for
`KAMOTSU`. The tested package discharged 5,090 obligations.

```sh
set -eu
here=formal/lean/audit/S1/open_cases
work=$(mktemp -d)
cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
printf '%s\n' '[capabilities]' 'allow = ["alloc","env","fs","io"]' \
  '[policy]' 'allow_partial = false' > "$work/policy.toml"
"$KAMOTSU" --package "$work" build --release --native-proofs --unreviewed
exe=$work/target/release/s1_open_cases
cp "$exe" "$work/image"
cp "$exe.ofuda" "$work/ofuda"
cp -R "$exe.evidence" "$work/evidence"
"$KAMOTSU" --package "$work" verify "$exe.ofuda" "$exe" --unreviewed --policy "$work/policy.toml"
"$KAMOTSU" --package "$work" build --release --locked --unreviewed
cmp "$exe" "$work/image"
cmp "$exe.ofuda" "$work/ofuda"
diff -r "$exe.evidence" "$work/evidence"
S1_OPEN_DRIVER="$exe" sh "$here/check.sh"
```

For the shared checker repeat the sequence with `here=formal/lean/audit/S1/loan_cases`,
`exe=$work/target/release/s1_loan_cases` and the final command
`S1_LOAN_DRIVER="$exe" sh "$here/check.sh" --live`. Replace the initial
source copy with `sh "$here/build.sh" "$work" "$KAMOTSU"` so that the
temporary package also contains the shared Core tree library. Its tested
build discharged 5,958 obligations. The live comparison builds the observers
of the production modules with the compiler named by `MAKOTO_SEED`.

The archived reports identify the original scripts by digest. Their
[historical fields](archive.json) remain unchanged. The release host
checks the replacement source, templates, plans, build script and
control fixtures against the driver digest before comparing those
fields. A change to the replacement closure requires a fresh comparison.

The driver digest covers 17 files, including [loan_counter.sh](../loan_counter.sh)
with its Makoto [execution observer](../observers/runs.mkt) and
[host.sh](host.sh), which freezes the self-hosted compiler with its
helper programs. Only `host.sh` changed since the observer update.
The `producers` and `prior-controls` outputs for boxes, loans and combined
matched the previous driver byte for byte. The shared check with `--live` compares
the three fresh traces and their proof sources against the 24-, 27- and
29-goal inventories.

For the archived proofs or live compiler checks, use the separate
pinned tools and packets described in [LoanCounter](../LOAN-COUNTER.md),
[OpenLoans](../OPEN-LOANS.md#reproduction),
[OpenBoxes](../OPEN-BOXES.md#reproduction) and [Combined](../COMBINED.md#reproduction).
The focused checks alone do not establish the Lean theorems.
