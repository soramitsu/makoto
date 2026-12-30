# Semantic checks for the integrated arithmetic shift and MOPS repairs

[The replay](integrated_proof.py) checks the repaired Sail runtime and
the four MOPS execution bodies in the [joint build](integrated_build.py).
It also rebuilds the [constraint variant](constraint_guards/README.md) and
checks every byte outside the changed constraint definition. Both builds
use the same shift helper, MOPS size choices and loop bodies.

The proofs concern the operations described below. The ARM64 assurance
stage remains **S0**. The [native memory trials](integrated-memory.md)
supply separate evidence about the linked objects and accesses at reset.

## Reproduce

The portable loop fixture needs jq, shasum and Kamotsu built from this
checkout. It checks all ten arms and 56 rejected changes.

```sh
sh formal/native/reconciliation/mops_loops/test.sh
```

From the repository root with the qualification packets unpacked, run

```sh
d=formal/native/reconciliation
q=target/services-02
packet="$q/qualification-sail-20261221"
arm="$q/qualification-dispatch-20261221/arm64"
effects="$q/qualification-effects-20261221"
archive="$q/qualification-integrated-20261222/proof"
python3.12 -OBS "$d/integrated_proof.py" --packet "$packet" --arm "$arm" \
  --effects "$effects" --archive "$archive"
```

The offline check reads the saved proof logs, validates their dependency
lists, regenerates the data and Lean sources and compares each archived
byte. For fresh proof checking, set `leanbin` to the Lean 4.30.0 `bin`
directory containing both `lean` and `leanchecker`, then run

```sh
work=$(mktemp -d)
python3.12 -OBS "$d/integrated_proof.py" --packet "$packet" --arm "$arm" \
  --effects "$effects" --out "$work/proof" --lean-bin "$leanbin"
```

The proof packet contains 26 Lean modules and 164 audited declarations.
The SHA-256 digest of `report.json` is
`81f363d28cc9f2cfd7f16814d0529f034e890d30ae630998b564e2d72523cddc`.

Both modes reject 56 edits to the normalized MOPS programs. The fresh run
also checks that Lean rejects 24 false claims about shifts, sizes, guards,
addresses, updates, direction and tags. It rejects warnings and checks
every reported declaration for dependencies outside `propext`,
`Classical.choice` and `Quot.sound`. The declaration count includes
proofs reused from the shift, size-choice and entry checks.

## Arithmetic right shift

[The magnitude proof](IntegratedShift.lean) follows the clamped loop in
`arith_shiftr`. First it divides the nonnegative magnitude by the power
of two. For a negative input the loop sets one bit of that quotient on
each iteration. `positions` characterizes those updates at every bit.
`exactMagnitude` proves equality to the full unsigned magnitude of
Lean's arithmetic right shift, covering width zero and amounts at or
beyond the width. `fullRange` proves both the output bound and the
signed integer equation.

[The LP64 proof](IntegratedShiftCall.lean) handles the mask for the
small-to-large conversion, the output conversion, carry-out and the
storage order. The quotient is written before reading the sign of the
source. `shiftMemory` requires distinct source and destination storage
and proves that all other locations keep their original magnitudes.
The static inventory in `shifts.json` covers all eight direct calls and
accounts for all six static references to each of 15 scratch variables,
including declaration, initialization, use and cleanup.
The remaining input is the formal parameter of `ASR_C`.

[The selector proof](IntegratedWires.lean) connects the repaired result
and carry to the earlier A32 operation `rotate`. The wrapper forwards
the carry input on a zero shift. [The generator](wire_tables/src/main.mkt)
reconstructs both bank definitions from the Sail and C helper bodies and
compares the terms with the earlier A32 packet. `IntegratedBank.checked`
checks all 8,448 selectors for ASR with the kernel. `arithmeticShift`
covers every 32-bit input, all 256 amount bytes and both carry values.

The arithmetic model assumes canonical input magnitudes, an amount in
`[0, 2^64)` that survives `mpz_get_ui`, the LP64 GMP function contracts,
live separate allocations and successful memory operations. Distinct
scratch names alone cannot establish pointer separation or lifetime.
Caller-specific reachability of these conditions remains open.

## Memory operations

The reader reruns the Sail and C dataflow projections for CPY, CPYF, SET
and SETG, checks each result against the earlier execution packet, and
rechecks reply scope. [The loop reader](mops_loops/README.md)
matches the guards, carried slots, block-size assertions, descriptors,
copy buffer updates, read and write arguments, register writes and
loop exits. It checks eight outer loops and two nested tag loops. The
CPY direction split gives ten execution arms in `steps.json`.

* `IntegratedRows.projection` relates the extracted word expressions for
  all ten arms to the [cursor](IntegratedCursor.lean) and
  [step semantics](IntegratedStage.lean) for every word-level loop head.
  The emitted terms specialize the size choices to one byte for copies
  and SET and one 16-byte granule for SETG. They collapse a full-byte
  slice to the byte read, a replicated byte to a width and a literal,
  the duplicate CPYF slice assertion to one predicate and the bounded
  tag loop to one tag request. The proof includes the required alignment
  and positive width checks. The normalized flag assignments are
  represented as a single NZCV update.
* [The initial state](IntegratedStart.lean) uses a zero prologue and
  epilogue byte count. The Main count is the saturated size. More
  generally a stage can leave a residual count under `Good`. Reverse
  traversal is confined to CPY, total size is below 2⁶³ and SETG
  observes its alignment conditions. `lengthExact` proves that a
  stage with `n` blocks returns the full request list and final
  head precisely when its iteration budget reaches `n`.
* [The streaming theorem](IntegratedStream.lean) proves the same
  sequence during execution, stopping at the first raised request.
  An abstract driver can change state even as it raises. If each
  primitive returns or raises, sufficient budget excludes both cutoff
  and assertion failure. [The flat driver](IntegratedStore.lean) can
  fault before any request. It keeps the exact completed prefix,
  including a successful byte load before a failed store, or a
  successful granule write before a failed tag request.
* [The stage composition](IntegratedProtocol.lean) uses the generated
  [setup and continuation expressions](mops_setup/README.md).
  `delivery` separates invalid SETG alignment, successful completion
  and interruption at the first failed Main request. `success` gives
  completion with the exact block budget and no injected failure.
  [The postcondition](IntegratedFinal.lean) fixes the final count,
  cursor registers, NZCV, tag and data effects and preservation of
  addresses outside the destination interval.
* [The overlap theorem](IntegratedOverlap.lean) gives the exact byte
  result even for destructive CPYF and 64-bit address wraparound.
  Number accesses from zero in traversal order. Let `p` be destination
  minus source for forward copies and source minus destination for
  reverse copies, modulo 2⁶⁴, treating zero as 2⁶⁴. The value written
  at step `j` is the original source byte at step `j % p`.
  `memmove` gives the simpler original-byte result for CPY when the
  low 56-bit destination end is below 2⁵⁶ and the source end is at
  most 2⁵⁶. SET and SETG fill with the low byte of S.
* `allTags` identifies exactly the logical tag positions. SETG writes
  bits 59 through 56 of each granule address. The pinned Sail
  `PhysMemTagWrite` returns an undefined status. The native check saw
  no changes to the runtime's separate Boolean tag sentinels. Four-bit
  physical tag behavior remains open. [The alternate driver](IntegratedSilent.lean)
  acknowledges tag requests without writing tag storage. `erasure`
  proves that data, registers and request-based failures agree with the
  logical model while the alternate driver's tags keep their original values.

The three-stage result assumes admitted distinct register roles,
unchanged options, successful setup and register plumbing, no external
interference and the selected Sail choices. The flat driver treats data
requests as atomic and models a completed prefix before exception entry.
The richer driver exposes a state-changing fault without assigning it
physical semantics. The Python readers, normalized expression mapping
and helper contracts remain trusted. A full proof still needs raw Sail
and C operational semantics, ABI and storage invariants, memory-system
and tag-access behavior, exception dispatch and rollback, object-code
correspondence and whole-machine refinement.
