# Supplemental execution replay

Run `sh formal/native/reconciliation/concrete_runs/test.sh` with Kamotsu
from this checkout, or pass a built checker as the first argument.
The portable fixture has 483 targets, four outcomes and two initial
banks. Its inventory and report hashes come from the original reader.
The fixture deliberately fails the production report pin.

Use [the launcher](../concrete_supplement.sh) with the paths in
[the concrete replay](../concrete.md#reproduction). Set `CONCRETE_RUNS`
to select a prebuilt checker. Set `PYTHON` to the interpreter for the
remaining Clang and Sail bindings in [concrete_replay](../concrete_replay.py).

* [Target selection](src/targets.mkt) checks the complement against the
  joint CSV and effect table. Only the 64 count functions lack programs.
* [Replay](src/traces.mkt) compares both C images in each bank, including
  the status and terminal result. It checks the ordinal, positive step
  count and outcome of the corresponding Sail execution.
* [Report assembly](src/main.mkt) requires matching memory logs, hashes
  all seven data files and verifies the report pin. An archive must
  contain exactly those files and the matching report.

The fixture used for comparison with the original driver substituted
local input and report pins in a disposable build. Both CLI paths
matched all eight files with modeled external observations. Changes
to each file, omissions, an extra file and invalid arguments produced
23 paired refusals. The production checker rejected the fixture. A
fresh run with the complete historical packet remains outstanding.
