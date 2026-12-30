# MOPS in the two combined Armv9.4-A builds

[The replay](memory_receipt/README.md) checks CPY, CPYF, SET and SETG at all
40 decoder call sites and all 200 argument positions from the
[earlier size-choice experiment](effect-mops.md). Both complete objects
include the positive block choices and the repaired Sail integer shift.
One also uses the [provisional constraint policy](constraint_guards/README.md).
That policy selects `Constraint_UNDEF` on `MOPSOVERLAP31`. Sail also
permits `Constraint_NOP`. The guard and native results here use the
selected choices and do not quantify over possible replies.

## Reproduce

Use Kamotsu built from this checkout. Run the portable trial fixtures
from the repository root with jq, shasum and xz.

```sh
sh formal/native/reconciliation/mops_trials/test.sh
sh formal/native/reconciliation/mops_observer/test.sh
sh formal/native/reconciliation/mops_setup/test.sh
sh formal/native/reconciliation/mops_dispatch/test.sh
sh formal/native/reconciliation/memory_receipt/test.sh
```

The archive check authenticates the
earlier MOPS table, reads the pinned Sail and combined C sources,
reconstructs both trial suites and all expected observation bytes,
regenerates the Lean sources, checks the dependency logs and matches
the exact file inventory. It uses the Makoto readers and archived logs
and runs without the Arm objects or Lean.

```sh
d=formal/native/reconciliation
q=target/services-02
packet="$q/qualification-sail-20261221"
arm="$q/qualification-dispatch-20261221/arm64"
effects="$q/qualification-effects-20261221"
archive="$q/qualification-integrated-20261222/memory"
python3.12 -OBS "$d/integrated_proof.py" --run-memory --packet "$packet" --arm "$arm" \
  --effects "$effects" --archive "$archive"
```

For a fresh native run use the outputs of
[the combined build](integrated_build.py) and the policy build with
their original macOS ARM64 toolchain and GMP. Set `leanbin` to the
Lean 4.30.0 `bin` directory. The trial links use `/usr/bin/clang`.
The fresh run invokes Lean and `leanchecker` and checks that Lean
rejects each of 14 false claims.

```sh
work=$(mktemp -d)
python3.12 -OBS "$d/integrated_proof.py" --run-memory --packet "$packet" --arm "$arm" \
  --effects "$effects" --build "$q/armv9-integrated-20261222" \
  --policy-build "$q/armv9-policy-20261222" --gmp /opt/homebrew/opt/gmp \
  --lean-bin "$leanbin" --out "$work/memory"
```

The expected SHA-256 of `report.json` is
`23637ded2f86bdb23a3cade1365de324b950d738642f2a5a87c4e801d193bb21`.

## Dispatch and stage checks

[The receipt reader](memory_receipt/src/main.mkt) compares the Sail and C A64 routes and
LoadStore rows. [The dispatch reader](mops_dispatch/README.md) tests
all preceding guards in order while leaving the three five-bit
register fields free. The table
in `words.json` covers 40 options × 3 stages × 4 size fields. A SET or
SETG encoding first selects CPYF or CPY with `op1 = 3`. For `sz = 0`
the copy decoder raises `Error_See` and the retried scan reaches the
set decoder. A bad `sz` fails before the retry. The reader checks the
relevant wrapper arguments, branch tests and call targets. The native
runs independently check the final selector number after each step.

The six Lean modules have 50 audited declarations. They address the
following questions.

* [Setup](IntegratedMemory.lean) describes the prologue for arbitrary
  64-bit destination, source and count, either option and all four
  operations. [The bit-vector proof](IntegratedMemorySetup.lean)
  connects masked high bits to saturation, unsigned overlap to
  modulo-2⁵⁶ addition, and low nibbles to granule alignment. It covers
  wraparound, the signed count and the zero-length SETG exception to
  the destination alignment check.
* [The prologue reader](mops_setup/README.md) matches the Sail
  fragment and evaluates the corresponding generated C from entry to
  the Prologue arm up to the pre-size call. It follows local copies,
  conversions, branches and arithmetic. `IntegratedMemoryExtracted`
  compares those expressions with the setup equations. For every valid
  input `writeback` gives the values proposed for the destination,
  source, count and flags. `rejected` characterizes alignment aborts.
* [The continuation reader](mops_setup/src/evaluator.mkt) reads the
  non-prologue arm through the count, mismatch and alignment tests.
  `IntegratedMemoryGate` proves the extracted result equals
  [the stage check](IntegratedMemoryResume.lean) for arbitrary register
  values. An option mismatch takes precedence over a nonzero epilogue
  count and SETG alignment. With unchanged configuration and no
  intervening change to the prologue results, `resumeMain` supplies
  the prepared count. An Epilogue enters normally with count zero.
* `IntegratedMemoryObserved` checks all 264 distinct setup inputs and
  outcomes read from the 1,376 prologue observations. `trials.json`
  maps each case to the relevant check and exact byte offsets.

These are proofs about projections. The readers and process host, their primitive
interpretations and the identification of the matched Sail fragments
with the Lean equations are trusted. They assume successful allocation
and scratch initialization, correct bit-vector and integer conversions,
the alignment helper at granule 16 and synchronous exits on mismatch
or abort. The generated direction fallback and zero-size checks are
false, pre-size and post-size are zero, and both ill-formed-parameter
checks are false. Register reads, descriptor construction, exception
delivery, the memory hierarchy and C implementation behavior still
require separate semantics for a whole-handler equivalence proof.

## Whole-object execution

[The host](integrated_proof.py) starts a fresh process per program per
link. The [generated driver](mops_observer/README.md) runs `model_init`,
selects option B when requested
and calls `z__InitSystem`. It seeds only instruction RAM, data RAM and
Boolean tag sentinels. MOVZ, MOVK and MSR NZCV set the input state.
Each instruction enters through `zstep_model`. The invalid decoder
cases run first at reset without any setup instructions.

[The independent Makoto interpreter](mops_trials/README.md) predicts the
reset snapshot, every subsequent snapshot and every monitored byte
event. It computes transfer order from the starting addresses and
ordinal and updates the reference memory after each write. This
distinguishes overlapping forward copies from reverse copies and
checks completed work at a subsequent fault.

| Observation | Both objects, per object | Extra cases on the policy object |
| --- | ---: | ---: |
| Programs | 1,536 | 2,112 |
| Instructions | 13,664 | 2,112 |
| Snapshots including reset | 15,200 | 4,224 |
| Monitored events including fetch | 101,544 | 8,448 |
| Completed Prologue, Main, Epilogue sequences | 1,056 | 0 |
| Exceptions | 400 | 2,112 |

The common cases cover both options at every selector, overlap, zero
and nonzero lengths, XZR store data and 80 saturation-only prologues.
The 400 exceptions comprise 160 wrong options, 80 nonzero epilogues,
64 read and 80 write faults at the 56-bit physical boundary, and
16 alignment faults. The additional suite covers 1,392 invalid register
combinations and 720 bad size fields. It exercises each individual
register restriction at every stage and option. Each suite runs twice
per object. The clean link and the link with passive runtime observation
must produce identical snapshots. The archive stores shared results once.

* `inputs.bin` contains the little-endian configuration number, word
  count, instruction words and RAM seed for each program.
* `states.bin` stores 43 little-endian 64-bit words followed by 288
  data bytes and 18 tag sentinels. The words hold PC, current instruction,
  SEE, NZCV, EL, SP selection, nRW, ESR/FAR/ELR/SPSR at EL3, pending
  exception and X0–X30.
* `events.bin` stores four little-endian 64-bit words per event giving
  step, access kind, address and value. Observation is disabled during
  initialization and snapshots. The common suite reads 21,120 data
  bytes and writes 25,768 bytes in 23,248 blocks including 168 SETG
  granules.

Physical allocation tags remain open. The model's `PhysMemTagWrite`
in `src/mem.sail` is a TODO that returns an undefined status. The
generated helper also returns an undefined status. The runtime Boolean
tag table is a separate facility. Its sentinels stayed unchanged and
the monitored steps made no calls to its read or write functions.
The SETG results establish the observed data and register effects
under these reset settings. They give no evidence of four-bit physical
tag updates.
