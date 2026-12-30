# Alignment and guard controls

Run `sh formal/native/reconciliation/memory_guards/test.sh` with the
Kamotsu from this checkout or pass the path of the built checker as
its first argument. The fixtures use small synthetic source fragments,
diagnostics and partitions. The checks cover all 2,560 alignment
cases, missing and repeated mutation sites, changed partitions,
missing aborts and incorrect diagnoses.

For the full run use the [memory reproduction commands](../memory-calls.md).
[memory_controls.sh](../memory_controls.sh) uses the
[native argument reader](../memory_challenges/README.md) and
[symbolic observer](../memory_sources.py) to obtain authenticated
source files and decoded requests. The [Makoto driver](src/main.mkt)
uses its `edits` command to select requests and produce six coordinated
changes and twelve one-sided changes.
Each coordinated pair still has to agree under symbolic execution
before the request check can reject it.

The `alignment` command emits ten bytes per input. The first nine select
the C or Sail side, store or load, width, SIMD, joint transfer, address
residue, LSE, device and RCpc flags. The last byte selects cases that
also need a reference run with alignment enforcement off. The independent
symbolic interpreter observes each case. The `check` command compares
736 aligned partitions, requires 1,824 aborts, and checks all 18
rejection reasons in order.
