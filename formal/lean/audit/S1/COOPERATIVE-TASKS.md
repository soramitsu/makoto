# Cooperative task execution in S1

The [launcher](cooperative_tasks.sh) runs the scheduler of this checkout's
[interpreter](../../../../toolchain/interp) on one recorded program, runs
`CooperativeVM.lean` on the same program and compares both transcripts.
It needs Kamotsu, a built `makoto-seed` and the Lean 4.30.0 binary
directory with `lean` and `leanchecker`. The output must be a new directory.

```sh
driver=formal/lean/audit/S1/cooperative_tasks.sh
work=$(mktemp -d)
sh "$driver" --lean-bin "$(dirname "$(command -v lean)")" --out "$work/tasks"
sh "$driver" --archive "$work/tasks"
```

`makoto-seed` comes from `MAKOTO_TOOLS` (`target/toolchain`) and builds the
[observer](../../../native/cooperative/observer/build.sh).
`COOPERATIVE_OBSERVER` names one that is built already. The run also builds
19 modules from source, runs `leanchecker` on each, audits the dependencies
of 460 theorem declarations and requires Lean to reject eight false claims.

The output has four files. `makoto.txt` and `lean.txt` are the transcripts,
`tasks.json` is the program, and `report.json` has the digests of all proof
sources, the row counts, the Lean messages and the digests of the observer's
modules. The [reader](../../../native/cooperative/src/checks.mkt) has the
SHA-256 digest of everything in the report except the observer's modules,
`473eaf74bc961f7a053e14b03a8eedf57351efc6e2eeed61105f132c1da21ea0`.
A changed transcript, count, message or proof source is therefore refused.
A changed interpreter with the same transcript needs a new run, not a new
digest. `--archive` measures the sources of this checkout again, compares
both transcripts and requires exactly these four files.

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
interface. The results do not prove that all executions supply these
answers, that every program is well typed, that handles cannot be forged,
that counters always fit their machine widths, or that scheduling is fair.
They leave full S1 soundness and compiled execution correspondence open.

## Concrete checks

The [observer](../../../native/cooperative/observer) calls the scheduler,
synchronization, host and entry functions of the [interpreter](../../../../toolchain/interp).
It writes normalized observations for the 6,254-byte hand-built Core fixture
that the interpreter in Rust had in its test module. `CooperativeVM.lean`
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

These comparisons bind finite observations to the measured modules of
the interpreter. The kernel checks quantify over the corresponding Lean
models.

## The record of 22 December 2026

The first record compared the interpreter in Rust, before its return
conformance repair, with the same Lean programs. Its report has the digest
`1c66bcda0a811e410d256bea434e25aacbd2fceabbd557f63fbd2ad77bfd24a5`.
Its proof sources, driver and `cooperative_probe.rs` are in Git revision
`75826d8b`, which also has the repaired interpreter. The `exec.rs` from
before the repair is in `8dd6025b`. `git show REVISION:PATH` prints each
file. The packet itself is not in the repository.

The transcript of that record has the digest
`1ba83c119a8a3fc9911275e213490696c0f59a4dcbe1c7691578592b13d9c297`.
The interpreter in Makoto and Lean both give these bytes again. The
[test](../../../native/cooperative/test.sh) compares the new transcript with
this digest.
