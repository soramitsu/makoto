# Supplemental Windows claim planner

[The Makoto program](src/main.mkt) checks the direct proof inventories,
recovers the binders from each original Ukehi statement and emits the
Lean declarations and theorem targets. It also checks the coverage of
the general and direct proofs by obligation ID. Every question must have
one direct proof, including questions matched by the general generator.
Neither inventory may contain extra or repeated IDs.

[The plan](plans.json) records the Stats and TLS sites in order, the
independent FILES identities, the six Echo function counts and the
Crypto overrides. TLS tactics use @last@ and @previous@ for hypothesis
indices relative to the end of a statement. Each generated TLS module
has at most 16 statements. Changes to a tactic, statement, target or
module boundary change the output checked by [the regression test](check.sh).

[The replay driver](../windows_claims.sh) uses the [production observer](../observers/goals.mkt),
the [statement checker](../../../../native/s1_goals/src/service.mkt),
the [receipt checker](../../NativeProof/receipt_identity/README.md)
and the Lean toolchain. It supplies the planner with
the original statements, checks that the released inputs remain unchanged
and runs the resulting proofs. FILES already has checked-in theorems.
The planner extracts their types directly from [FilesReleased](../FilesReleased.lean)
and generates the type ascriptions used in the audit.

## Run the checks

From the repository root, put matching kamotsu and makotoc executables
on PATH. The test also uses jq and shasum. To build the planner once
and use it for multiple replays, run

~~~sh
audit=formal/lean/audit/S1
pkg=$(mktemp -d)
sh "$audit/claims/build.sh" "$pkg"
export S1_CLAIMS_DRIVER="$pkg/target/debug/s1_claims"
sh "$audit/claims/check.sh"
~~~

This exercises overlapping coverage, missing and repeated IDs, reordered
sites, altered metadata, and the distinction between refusal and proof.
For the full comparison, supply the output directory of the
[combined release audit](../real_goals.md#direct-proofs-of-every-windows-rules-v2-question).

~~~sh
sh "$audit/claims/check.sh" --observed /tmp/s1-claims
~~~

The [five hashes](goldens.txt) were captured from the earlier independent
generators using freshly emitted Core and Ukehi statements. They cover
236 declarations in 11 generated modules, 16 FILES propositions and
290 named audit targets. The test compares complete plans as compact
JSON with sorted keys. For FILES it supplies the expected replay base
and empty dependency lists to exercise source matching without a receipt
archive. Run the combined audit to check the actual evidence, replay
Lean proofs and audit their dependencies.

The `comparison` operation checks the comparison mode against the same
Core, ordered matches, declarations, refused bodies and verdict. A missing
report has no mode. A present report must supply a Boolean and enable
declarations.

For Gate and Echo, `values` removes the IDs already handled by the other
modules and produces the remaining 6 and 159 proofs. The [literal reader](src/ports.mkt)
recovers typed byte lists from Ukehi hypotheses and emits 20 decimal
lemmas. Lean checks the candidate values against the released definitions.
The separate `value_rows` operation uses the same tactics for the 40 parser,
27 shift and 33 frame statements. With `--observed` the test also compares
the complete supplemental modules, original IDs, ordered targets and these
three row proof sources against the previous implementations.

## Files replay

```sh
sh formal/lean/audit/S1/files.sh --inputs /tmp/s1-releases/inputs \
  --reviewed "$REVIEWED" --work /tmp/s1-files
```

Use a fresh work directory and the original reviewed `files.zip`.
[The replay planner](src/file_replay.mkt) builds the request from the
original Core bytes, Ukehi rows, Ofuda, both library files and the full
Lean source. All 16 altered types have to reach receipt verification.
The other nine controls change the inputs, ordering, context or evidence.
[The module list](files.plan) and [audit](files.lean.in) check the
original files in a fresh Lean directory. The driver writes `ids.json`
only after rechecking all inputs and comparing the replayed inventory.
