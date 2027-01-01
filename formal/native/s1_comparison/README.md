# S1 program comparison

Run `sh formal/native/s1_comparison/test.sh` with a Kamotsu built from this
checkout. The test checks the two printers, Windows fixture bytes, source
pins, command errors, common producer identity and report totals. No
archived release or Lean installation is needed for this test.

For the [complete comparison](../../lean/audit/S1/real_goals.md), run

```sh
sh formal/lean/audit/S1/real_goals.sh --work "$NEW" \
  --suite acceptance --makotoc "$MAKOTOC" --declarations --print-controls --require-all
```

The shell runs the [observer](../../lean/audit/S1/observers/goals.mkt) of the
Makoto modules and the Lean observer in private trees. The first one prints
each obligation itself (`s1_lines.mkt` beside it), and the shell records the
digests of its sources in the member `rust` of the report. `s1_comparison`
prepares the Lean printer and the service sources, checks every library pin
before and after fresh Core emission and hashes the Lean inputs. The
production generator and the Lean generator remain independent. [s1_goals](../s1_goals/README.md) checks
each ordered transcript, including refusals, example identifiers and
lemma laws. A body contributes only after a complete match. The final
report binds any requested release packets to one target and build.
`--require-all` reports a failure after writing the comparison if any
body was refused. This measures agreement of the questions. Goal validity
and release verification require their own proofs.

Without a cache every Lean module is built and checked with leanchecker.
Each `--lean-cache DIR` names an explicitly trusted tree. Ordinary cache
runs check the source beside the first object and compile both generated
modules. With `--host-questions`, only shared package parents are reusable.
Every available copy of such a source must match and the first copy
must have an object. The other modules are compiled and checked again.
The theorem audit checks the host declarations before the observer runs.

The templates in `base/` and `host/` retain the two generator entry points
and the comparison-specific printer additions. The printer body comes
from `DataGoalVM.lean` at run time. `host/support` supplies additional
roots for the host proof jobs. `host/modules`, `host/roots` and
`host/targets` specify the declaration audit. The Files templates follow
the service recipe in `scripts/check-windows-services.py`. The generated
body uses CRLF to preserve signed byte positions.

Set `S1_COMPARISON`, `S1_GOALS`, `S1_PACKAGE`, `S1_CALLS` and
`S1_CONTRACTS` to absolute paths to reuse trusted checker executables.
Otherwise the driver builds the required tools in a temporary directory.

Some Lean file comments retain the former driver name `real_goals.py`.
Those source bytes are part of the archived comparisons. Use
[`real_goals.sh`](../../lean/audit/S1/real_goals.sh) for current runs.
