# Supplemental Windows claim planner

[The Makoto program](src/main.mkt) checks the direct proof inventories,
recovers the binders from each original Ukehi statement and emits the
Lean declarations and theorem targets. It also checks the coverage of
the general and direct proofs by obligation ID. An overlap is allowed.
No ID may be missing, extra or repeated within either inventory.

[The plan](plans.json) records the Stats and TLS sites in order, the
independent FILES identities, the six Echo function counts and the
Crypto overrides. TLS tactics use @last@ and @previous@ for hypothesis
indices relative to the end of a statement. Each generated TLS module
has at most 16 statements. Changes to a tactic, statement, target or
module boundary change the output checked by [the regression test](check.sh).

[The Python host](../windows_claims.py) uses the production Rust observer,
the existing [release checks](../released_claims.py), the independent
receipt checker and the Lean toolchain. It supplies the planner with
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
[combined release audit](../real_goals.md#direct-coverage-of-the-remaining-windows-questions).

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
