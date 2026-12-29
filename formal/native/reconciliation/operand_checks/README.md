# Branch operand checks

With the Kamotsu from this checkout and the
[source reader dependencies](../grouped-arm64.md#sail-execution), run

```sh
d=formal/native/reconciliation
sh "$d/operand_checks/test.sh"
"$py" -OB "$d/branch_operands.py" --controls
```

The shell test takes an optional executable path. Its synthetic fixtures
exercise the required theorem order and axiom lists, malformed reports,
symbolic expressions, guarded control stack (GCS) source edits and
changed observations. The archive fixture supplies simulated counts
and verdicts.

The [Makoto driver](src/main.mkt) generates twelve symbolic branch
examples and eight call and return examples. The second command builds
those expressions with Z3, runs the independent operand reader and
passes its results back to the driver. The normal path and the active
GCS path use the same original call or return source for their baseline.

For the [full run](../branch-operands.md#reproduce), set
`MAKOTO_TEST_CORRESPONDENCE` to the checked correspondence directory.
That enables ten edits to pinned source and report bundles. Supplying
`MAKOTO_TEST_SAIL_SOURCE` and `MAKOTO_TEST_SAIL_SNAPSHOT` as well
enables the pinned body checks. The driver requires 20 GCS queries
and the complete set of 27 mutation results with no duplicates.
