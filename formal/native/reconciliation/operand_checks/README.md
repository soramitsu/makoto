# Branch operand checks

With the [self-hosted driver](../branch_terms/README.md) and the
[source reader dependencies](../grouped-arm64.md#sail-execution), run

```sh
d=formal/native/reconciliation
export MAKOTO_DRIVER="$(mktemp -d)/driver"
sh formal/native/toolchain.sh --prepare snapshot "$MAKOTO_DRIVER"
sh "$d/operand_checks/test.sh"
sh "$d/branch_operands.sh" --controls
```

The shell test takes an optional executable path. Its synthetic fixtures
exercise the required theorem order and axiom lists, malformed reports,
symbolic expressions, guarded control stack (GCS) source edits and
changed observations. The archive fixture supplies simulated counts
and verdicts.

The [Makoto driver](src/main.mkt) generates twelve symbolic branch
examples and eight call and return examples. The controls command builds
those expressions with [body_execution](../body_execution/README.md) and Z3, runs the [operand reader](../branch_terms/README.md) and
passes its results back to the driver. The normal path and the active
GCS path use the same original call or return source for their baseline.

For the [full run](../branch-operands.md#reproduce), set
`MAKOTO_TEST_CORRESPONDENCE` to the checked correspondence directory.
That enables ten edits to pinned source and report bundles. Supplying
`MAKOTO_TEST_SAIL_SOURCE` and `MAKOTO_TEST_SAIL_SNAPSHOT` as well
enables the pinned body checks. The driver requires 20 GCS queries
and the complete set of 27 mutation results with no duplicates.

## Regenerated proof ledger

The [replay launcher](../regenerated_replay.sh) uses jq and a Kamotsu built
from this checkout. Set `PYTHON` to select the Python 3.12 interpreter for
the remaining projection and Lean process bindings. The
[Makoto reader](src/ledger.mkt) authenticates both ordered theorem tables,
selects the 40 local sources and checks that the 16 supplied sources do
not shadow any of the 827 earlier modules. The five operand reports keep
their independent digest. All 56 logs must match the required declaration
order and axiom lists.

Fresh replay writes the summary, observations, reports and eleven generated
Lean modules into a new directory. Archive replay rederives the source and
report digests and compares every generated module. A trusted-object run
still assumes that the compiled dependencies correspond to their checked
sources. For a full replay follow the [regeneration guide](../regenerated-sail.md).
To include the saved ledger in the portable tests, supply
`MAKOTO_TEST_REGENERATED=/path/to/replay`.
