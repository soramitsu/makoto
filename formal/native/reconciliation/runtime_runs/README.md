# Results of the repeated executions

[Runtime replay](../runtime_replay.md) repeats 13 recorded sets of native
executions with the repaired `update_fbits`. This package reads what those
runs wrote. It runs no model.

| Command | Output |
| --- | --- |
| `executions PLAN FOLDER` | the rows of the sealed report |
| `files PLAN` | each set and the name of its result file |
| `counts PAGE` | the eight counters of an instrumented run |
| `streams PLAN FOLDER` | the digest of each file that a plan names, that of an empty file for a missing one |
| `same LABEL RECORDED OBSERVED` | a refusal with the first different byte |
| `bytes FILE LIMIT` | the start of a diagnostic as a printable text |

[replay.json](replay.json) names the sets, the digest of each result file and
how each output was compared. `insensitive` lists the parts whose output
cannot depend on the helper. A wrong body has to change every other output.
A call on which the two bodies differ is refused.

[runtime_replay.sh](../runtime_replay.sh) makes the result files and
[runtime_replay_packet.sh](../runtime_replay_packet.sh) seals them.

## Check

From the checkout, with a Kamotsu built from it, run

```sh
sh formal/native/reconciliation/runtime_runs/test.sh
```

An executable can be given as the argument. The test needs `jq`. It starts
from a small set of results and applies 33 changes. The expected rows and
refusals come from the script that this package replaces. `own` is the reason
of this package where the script gave none. The digests in `replay.json` are
those of the issued run.
