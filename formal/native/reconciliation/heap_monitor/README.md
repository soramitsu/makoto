# Sail heap monitor controls

Use Kamotsu built from this checkout. From the repository root, run the
portable checks with the following commands.

```sh
d="$PWD/formal/native/reconciliation"
sh "$d/heap_monitor/test.sh"
python3 -OB "$d/sail_heap.py" --controls
```

The first command uses synthetic snapshots, counters, linked addresses
and saved observations. The second invokes the source rewriter and
archive reader on fresh examples, including a dangling symlink. Neither
uses a model build.

The [Makoto program](src/main.mkt) checks the monitor counters before
the observer decodes the two snapshots. It generates 32 changes for a
short capture and 44 for a full capture, including a one-unit reduction
of every pinned total. The observer applies one edit at a time and
returns the decoder verdicts in order.

For the trusted local build and recorded data, follow the
[storage audit](../grouped-arm64.md#indirect-register-storage).
The `--run` option reads the snapshots. The `--build` option compiles
the [C probe](probe.c) and executes a fresh process for each of 15
cases. Two must close normally and 13 must refuse at sample 1 with
their specific monitor diagnostics. When both options are present,
Makoto also checks the linked register placement digest, a single
16 KiB-aligned slide and separation of indirect blocks from all
linked sections. These checks rely on the observer's symbol extraction
and on the monitored operations being reported.
