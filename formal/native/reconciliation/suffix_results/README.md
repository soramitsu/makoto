# Scalar publication checks

Run from the repository root with Kamotsu from this checkout. The
[linked checks](../grouped-arm64.md#reproduction) describe the Python
environment for Capstone and Z3.

```sh
d=formal/native/reconciliation
sh "$d/suffix_results/test.sh"
"$py" -OB "$d/vector_scalar.py" --result --controls
"$py" -OB "$d/vector_scalar.py" --result --kind chain --image "$image" --mutations
```

Use `--kind slices` and its matching image for the second layout.
[The Makoto rules](src/rules.mkt) map the opening, live and post-merge
limbs to registers and stack slots. They generate SMT-LIB assertions
for loop entries, backedges, the common publication at word 1243 and
returns. A direct fast return publishes the accepted prefix. A checked
return can also advance by one row. The mixed loop must refute both
normalizations and the complement, including malformed rows.

[The observer](../vector_scalar.py) supplies the Capstone access analysis
and substitutes the independent [row and publication equations](../adaptive_proof.py).
It proves the two universal carry identities before rewriting any
expression. A timeout or an unknown verdict fails the check. The native
reader reconciles the solver groups with the access path counts, requires
a counterexample that reached each edited word and hashes all three
input snapshots. The [grouped reader](../grouped_reports/src/main.mkt)
also checks the measured report totals and link identities.

## Fixture scope

`fixtures/code.gz` contains a synthetic 6,108-byte suffix followed by
a 1,688-byte caller. It retains the ten original mutation words and
the call. The test checks the generated plans and reports, changes
every edited instruction, and rejects stale controls, missing or
inconclusive cases, inconsistent paths and premature counterexamples.
When Z3 is on PATH the test independently refutes the negation of
both generated carry identities.

The migration compared the old and new initial states, carry rules,
join updates and 16 groups of assertions on arbitrary symbolic limbs.
Of 385 pairs, 373 were syntactically identical and Z3 proved the
remaining 12 equivalent. Both observers found a counterexample for
each of 16 unconstrained transfers and agreed on all 20 refutations
with contradictory premises. The reports for both layouts with and
without edits matched byte for byte using synthetic transfers constrained
by the original equations. Edited-word controls in that comparison
checked the changed instruction encoding. The measured images are
required to establish the 55 paths, 64 arithmetic refutations and
semantic effects of the ten edits on the actual linked functions.
