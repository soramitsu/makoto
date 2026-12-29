# Sail heap monitor controls

Use Kamotsu built from this checkout. From the repository root, run the
portable checks with the following commands.

```sh
d="$PWD/formal/native/reconciliation"
sh "$d/heap_sources/test.sh"
sh "$d/heap_capture/test.sh"
sh "$d/heap_monitor/test.sh"
sh "$d/heap_trials/test.sh"
sh "$d/heap_links/test.sh"
sh "$d/sail_heap.sh" --controls
```

The shell tests cover source rewrites and check the wire formats without
a model build. The final command exercises the combined observer, including
a dangling symlink.

The [frame reader](src/frames.mkt) checks two ownership forests. It
validates the counters, allocation and access extents, serials, parent
types, linked placement and absence of overlap. The two layout digests
exclude addresses. The `first` fixture preserves serials and relative
register placement from a local first-step execution with a synthetic
boot image. It assigns deterministic addresses to the indirect blocks.
The portable timeline comparison checks 608 callback fields and 37
instruction bytes. Full [epoch replay](src/epoch.mkt) also authenticates
the opening, derives the command from it and checks which serials survive.
Set `MAKOTO_TEST_EPOCH_RUN` to an absolute path to repeat this check with
the original first-step archive.

The [mutation planner](src/main.mkt) works from the two snapshots. It generates 32 changes for a
short capture and 44 for a full capture, including a one-unit reduction
of every pinned total. The [observer](../heap_trials/src/main.mkt) applies every edit to the
original data or counters. Its portable test compares all 76 edited buffers
with digests from the previous implementation. The driver calls the
independent decoder once per edit and returns the verdicts in order.

For the trusted local build and recorded data, follow the
[storage audit](../grouped-arm64.md#indirect-register-storage).
The `--run` option reads the snapshots. The `--build` option compiles
the [C probe](probe.c) and executes a fresh process for each of 15
cases. Two must close normally and 13 must refuse at sample 1 with
their specific monitor diagnostics. When both options are present,
Makoto also checks the linked register placement digest, a single
16 KiB-aligned slide and separation of indirect blocks from all
linked sections. The [symbol reader](../heap_links/src/main.mkt) uses
`std::macho` to extract sizes and alignments from the object and addresses
from the executable. It checks the regenerated root declarations before
sending the address inventory to `model_storage` for overlap checks.
Set `MAKOTO_HEAP_BUILD` to a local model directory with the generated header,
object and executable to exercise the full reader in its portable test.

The monitor assumes the C ABI, valid object provenance, the allocator
and GMP contracts, the generated C translation, complete reporting of
monitored operations and absence of races. A boundary snapshot alone
cannot rule out transient violations within an instruction.
