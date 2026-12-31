# Cooperative task execution in S1

From the workspace root, check the archived transcripts and source bindings using

```sh
packet=target/services-02/qualification-semantics-20261222/tasks
driver=formal/lean/audit/S1/cooperative_tasks.sh
sh "$driver" --archive "$packet"
```

To run the Makoto observer, Lean checks, negative controls and Lean VM again,
provide the Lean 4.30.0 binary directory containing both `lean` and
`leanchecker`. `COOPERATIVE_OBSERVER` names a built
[observer](../../../native/cooperative/observer/build.sh). Without it the
launcher builds one with `makoto-seed` from `MAKOTO_TOOLS`
(`target/toolchain`). The output must be a new directory.

```sh
work=$(mktemp -d)
sh "$driver" --snapshot "$packet" \
  --lean-bin "$(dirname "$(command -v lean)")" --out "$work/tasks"
sh "$driver" --archive "$work/tasks"
mkdir "$work/fixed"
git archive 75826d8b | tar -x -C "$work/fixed"
sh "$driver" --archive "$work/tasks" --repair "$work/fixed"
```

This packet records the interpreter **before the return conformance repair**.
Both commands authenticate the interpreter manifest and source files in
`interpreter.json` before using them. Build Kamotsu from this checkout.
The [Makoto reader](../../../native/cooperative/src/inputs.mkt) measures
the archived Rust sources and the Lean inputs at `75826d8b`, including the historical
driver as inert bytes. By default the launcher extracts them with
`git archive`. Supply `--sources ROOT` to use a local copy of those
sources. Omitting `--snapshot` in a fresh run requires a source tree
with the pre-repair interpreter. The repair check requires the one
reviewed change in `exec.rs` and runs the interpreter of this checkout against
the archived Lean transcript and Core. The archive check verifies the exact
file set, report and source
hashes and compares the entire pair of transcripts again. A new execution
also builds 19 modules from source, runs `leanchecker` on each, audits the
dependencies of 460 theorem declarations and requires Lean to reject eight
false claims. Both modes change one row per family and require detection.

## What the theorems establish

- `Cooperative.lean` models single-use wake delivery, cancellation, permits,
  join waits and saturating sleeps. Cancellation takes priority over an
  existing permit, which takes priority over park expiry. An unpark followed
  by cancellation preserves the pending result. Reversing these events keeps
  the cancellation result and records a permit. Join waits survive both.
- `CooperativeSchedule.lean` selects among runnable tasks in identifier order
  using wrapping SplitMix64 only for multiple candidates. It proves dispatch
  returns an active task, never decreases the clock and removes just the
  chosen task up to permutation for distinct identifiers. If no task is
  runnable, expiry selects the least deadline with identifier tie breaking.
  The all-ones deadline is excluded even for saturated sleeps. Dispatch
  fails exactly when no task is runnable and no finite expiry exists.
- `CooperativeLife.lean` relates a per-worker phase model to separate
  scheduler fields. It proves conservation of the join or detach right,
  finishing and release across finite successful histories and exactly-once
  delivery for both orderings of finish and join. This model takes the
  initial owner as input. Full validation of transfers remains open.
- `CooperativeCells.lean` connects load, store, swap, compare-exchange and
  wrapping addition to `Tasks.Fire` and proves lock, return and consuming
  operations on a store distinguishing absent, held and available cells.
- `CooperativeNetwork.lean` and `CooperativeCore.lean` use the actual Core
  statement and direct callee to identify spawn, lock entry, the 18
  synchronization intrinsics and the supported clock and sleep calls.
  The pool tracks suspended stacks, seed, ticks, wake results, cells, locks
  and replies. It enforces a 4,096-task live limit. The theorem
  `Makoto.S1.Cooperative.Network.fromEntry` lifts `Raw.simulation` to every
  program, entry, seed, budget and finite sequence of data answers. Projecting
  all machine cursors to residual blocks yields the same complete modeled
  state as executing with residual blocks.
- `CooperativeShared.lean` and `CooperativeBytes.lean` extend this to every
  prefix of a run from any byte string accepted by `Raw.decode`.
  `Network.fromBytes` also establishes any supplied predicate indexed by
  cell and payload for every available payload in both systems, including
  cuts where the main task is suspended. Dynamic obligations are local to
  cell creation, store, swap, successful compare-exchange, the wrapping
  function and unlocking. Failed comparisons impose no condition on the
  unused replacement.

The source and cursor semantics share the scheduler and data interface.
Local evaluation, branch conditions, match arms, call success, host results,
allocation, operand values, wrap arithmetic and frame writes remain at that
interface. The results do not prove that all Rust executions supply these
answers, that every program is well typed, that handles cannot be forged,
that counters always fit their machine widths, or that scheduling is fair.
They leave full S1 soundness and compiled execution correspondence open.

## Concrete checks

The [observer](../../../native/cooperative/observer) calls the scheduler,
synchronization, host and entry functions of the [interpreter](../../../../toolchain/interp).
It writes normalized observations for the 6,254-byte hand-built Core fixture
from the interpreter's test module. The recorded packet used `cooperative_probe.rs`
in a copy of the interpreter in Rust. `CooperativeVM.lean`
decodes those exact bytes. For the last row family it executes both
control representations using fixture-specific worker identifiers, join
operands and return values and checks the output against an independent
formula using at most three draws. This test program bypasses validation.

| Recorded family | Rows |
| --- | ---: |
| Three tasks, ten states per task, five seeds | 5,000 |
| Park, sleep and sleep-until including boundary deadlines | 420 |
| Cancellation and unpark sequences, lengths zero through seven | 2,550 |
| Five atomic operations on boundary bytes | 625 |
| Lock, replacement, repeated lock and unlock, consumption | 256 |
| Join or detach before or after finish | 256 |
| Complete two-worker Core program outputs | 256 |
| **Total** | **9,363** |

These comparisons bind finite observations to the frozen Rust source.
The kernel checks quantify over the corresponding Lean models.
