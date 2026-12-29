# Branch states across Sail revisions

Use Kamotsu built from this checkout. The portable test checks both
branch projections, restart corrections and control observations. The
second command uses the [vector audit environment](../regenerated-run.md)
to exercise the real file and packet readers on temporary examples.

```sh
d=formal/native/reconciliation
sh "$d/regenerated_branches/test.sh"
"$py" -OB "$d/regenerated_run.py" --controls
```

The [Makoto decoder](src/main.mkt) reads instruction words at scheduled
PC offsets, computes signed branch targets and checks the next PC
against the target or fallthrough. For an indirect return it requires
the exact RET X30 instruction. The independent schedule provides the
successor and final stop of each segment.

The previous model records the initial branch kind. The new model
starts with RESET and records the last taken kind at each step.
Rejoining process recordings preserves taken samples and adjusts only
the three kind bits of fallthroughs. The program reports how many
samples changed in each segment.

The [observer](../regenerated_run.py) collects results for 57 changed
inputs, including the build records, control words, branch samples
and packet stream. It also checks packets on both sides of the 4 MiB
reader boundary. Running the controls alone does not qualify a model
build or a retained recording.
