# Replaying the comparison studies

Use a Kamotsu built from this checkout. The standalone checks use jq.
The [native timing fixtures](../grouped_reports/src/study.mkt) also
exercise the independent benchmark gate through the archive host.
Those controls need no solver or emulator.

```sh
export KAMOTSU="$(command -v kamotsu)"
d=formal/native/reconciliation
sh "$d/study_reports/test.sh"
sh "$d/grouped_reports/test.sh"
python3.12 -BS "$d/qualify_collected.py" --controls
```

With the original measurement tree, choose a new directory per command.
Each command exits with status 2 if the measurements are valid and any
required block misses its gate. An invalid archive fails before a summary
is written. No timed program is run.

```sh
work=$(mktemp -d)
e=target/services-02
python3.12 -OB "$d/qualify_collected.py" --relink --evidence "$e"
python3.12 -OB "$d/qualify_collected.py" --consistency --evidence "$e" --output "$work/history"
python3.12 -OB "$d/qualify_collected.py" --grouped --evidence "$e" --output "$work/grouped"
python3.12 -OB "$d/qualify_collected.py" --replicas --evidence "$e" --output "$work/replicas"
```

The separate `--relink` mode authenticates the C and four Rust sources
in a private directory before compilation, then rechecks them together
with the Mach object before linking. The [image inspector](../../image/src/main.mkt)
compares the sections, mapping, fixups and resolved batch call of each
retained image with the fresh build. Makoto checks that each comparison
names the correct original, new image and batch function. This mode runs
Clang and Rust without executing the study programs.

For a new pair add `--study PATH` to `--replicas`. Both retained clocks
stay pinned. The new pair must use the same builds in both runs and match
the independently inspected links, including all 16 sections.

The [host](../qualify_collected.py) reads the archives through the original
benchmark readers. They check the images, disjoint windows and raw clock
observations. The [Makoto checker](src/main.mkt) consumes those freshly
computed records with sorted object keys and the checkout's [plan](plan.json).
It reconstructs the sorted clock identity, compares each pair of builds,
counts the gates and computes the per-study, per-workload and combined
statistics. Speedups are finite nonnegative ratios. Their binary64 values
are emitted as exact decimals before the host serializes the final JSON.

The short-study score includes four 120-pair studies. The 600-pair study
is reported separately. The grouped replays also require CPU balance and
both execution orders on both clocks. The four-study report checks each
strict decision against the benchmark's independent `blocked.consistent`.
The standalone tests use synthetic clocks and temporary fixture pins.
They establish no performance result for the retained executables.
