# Last writes at Arm execution entry

[The packet host](operand_proofs.py) reopens the pinned Sail definitions,
repaired C, dispatch slices, call signatures and [operand histories](execution-operands.md).
It selects every `writes` root in the [remaining argument list](operand_inventory/src/main.mkt).
There are 2,810 positions at 1,446 static calls in 984 decoders, with
9,842 assignment alternatives. A further 576 local histories feed the
scalar projection. Together the two lists touch 1,210 decoders.

| Direct argument | Positions |
|---|---:|
| Integer | 1,378 |
| Enum | 769 |
| Boolean | 545 |
| Bitvector | 118 |

## From syntax to the selected value

[The Makoto path reader](decoder_syntax/README.md) walks the two control
structures separately. On the Sail side it expands conditional right
hand sides and records the ordered misses of prior match arms. On the
C side it follows case tests, the failure label at the end of each
block and the jump over later cases. The [predicate reader](predicate_terms/README.md)
reconstructs short-circuit
temporaries, the first store behind copies and the sequence of writes
to the underlying local. It compares the tests, branch polarity,
assignment expressions, number and order of alternatives. A constraint
test is tied to the argument of the preceding `ConstrainUnpredictable`
call in each language.

There are 445 instances where the generated code elides a final pattern
test. For each instance the reader checks the scrutinee width and
enumerates the bit patterns of that width. The ten different tables
receive separate Lean exhaustiveness proofs. The `residual` theorem
shows why the last test succeeds after all earlier misses. Another 34
elisions rely on the pinned `HaveFP16Ext() = true` definition.

[The Makoto value reader](predicate_terms/README.md) resolves fields at their
opcode offsets, enum members at their declared ordinals, and locals at
the assignment or test where they are read. For instance, the scale
switch has four tests on a copied integer. A store in an earlier arm
can precede a later test in the C file. Opposite path literals exclude
that store when the later comparison runs. The scalar consumer gets a
fifth copy after the switch.

[The Lean proof](ExecutionWrites.lean) evaluates source guards and
right hand sides from a common instruction word and state observations.
The C interpretation uses shifts and masks, a sign-bit test,
short-circuit decisions and forward stores. The source interpretation
uses bitvector operations and selects the last enabled alternative
by priority. `winning_write` identifies the original assignment at the
selected index. `terminal` gives an in-range ordinal and an
`ExecutionOperands.Argument Unit` shared by both evaluations. It
requires `ConditionPassed` on the A32 paths with that outer condition.
`equal` also covers the absent result if the condition fails.

The [binding reader](write_traces/src/bindings.mkt) assigns each
normalized program an index on first use. It records the source and C
line numbers, guards, removed cases and required replies.
The [generator](write_traces/src/main.mkt) emits 274 distinct traces.
Every row starts with an initializer (2,502), two complementary branches
(868), or three exhaustive branches (16). The proof covers arbitrary
later writes, including overlapping guards. The checked syntax reader
binds these traces to positions. Lean checks the normalized programs
and the transfer lemmas. The reader and its source and C parsers are
in the trusted base for that binding.

## Reads before a later update

There are 1,154 reads of the 576 locals in 1,035 scalar argument
positions. The [reader](write_traces/src/consumers.mkt) uses the assignment that reads the local to
bound the history. In 68 cases `tagchecked` reads `wback` before
writeback can be suppressed. These reads select ordinal zero of a
one-event prefix. The later `wback` argument at execution entry still
uses both events. Passing the terminal index for the entire history
to the earlier consumer would read a later assignment.

Each local selector is scoped to its decoder. Its ordinal can be
widened from the visible prefix to the original list of alternatives
without changing the index. The visible lengths are 1 for 68 rows,
2 for 325, 3 for 71, 4 for 71 and 5 for 41. There are 46 gated local
rows and no additional primitive replies for these locals.

## Assumptions and evidence

The claim concerns values at corresponding, normally reached execution
calls. It assumes the external integer and bitvector operations have
their mathematical meanings, conversions are representable and the
runtime storage represents the designated values. It does not show
that both decoders reach the same call or take the same exception,
or that the execution body has the same effects.

* For 1,564 direct positions there is no external reply or outer gate.
  Another 662 use only `ConditionPassed`. The remaining 584 use one or
  more state or helper replies, including 149 also gated by
  `ConditionPassed`. The reply arguments are recursively projected.
  A common `Frame.reply` supplies the same normalized answer at the
  same key and arguments, including the appropriate tuple component.
  The keys cover FPCR, FPSCR, PSTATE carry, rounding, shifts, immediate
  expansion, FP constants, bitmask decoding and the named unpredictable
  constraints. This is a premise about these observations. Their full
  implementations and state effects are outside the last-write lemma.
* The source interpretation instantiates unspecified values with the
  simultaneous C choices. These are zero, false, all zero bits or
  the first enum member. The reader checks the underlying `UNDEFINED(lbits)`
  zero fill and 19 generated enum initializers. There are 1,187 direct
  and 89 local histories with an explicit `undefined` initializer.
  This counts syntax, including subsequently overwritten values.
  On these inputs the result is an allowed choice. Arbitrary distinct
  source choices need not agree.
* `positions.json` lists zero-based decoder, call and argument triples.
  `bindings.json` adds the two names, trace index, required replies and
  store records. Each record carries the zero-based line indices in
  the normalized bodies, the paired guard sites and their polarity,
  and any erased tests. `traces.json` indexes the normalized programs.
* `locals.json` lists the decoder, source name, C storage name, trace
  index, visible length and required observations. `prefixes.json` adds
  the complete length, C use line and source consumers with their
  call, position, use line and containing expression path.
* The nine controls change a source or C guard, reorder the source
  values, alter an emitted assignment, retarget an exit, add an unknown
  transfer, disable FP16, remove a match case, or remove all initial
  coverage. The prefix reader separately rejects all 68 stale indices.

## Reproduction

Use `kamotsu` and `makotoc` built from this checkout on PATH. Run
`sh decoder_syntax/test.sh` and `sh predicate_terms/test.sh` from this directory to check the reader
against the standalone write and predicate fixtures. See the
[decoder regression commands](README.md#decoder-and-operand-regressions) for generated inputs.

Run from this directory using Lean 4.30.0 and Python 3.12. Set `base`
to the folder containing the three qualification trees and `leanbin`
to the Lean binary directory. Use an empty destination path. A fresh
run invokes Lean and `leanchecker` on three modules, auditing 45
declarations including imported operand lemmas. Archive mode recomputes
the bindings and checks the generated contents and pinned logs without
running Lean.

```sh
ulimit -S -s 65520
packet="$base/qualification-sail-20261221"
arm="$base/qualification-dispatch-20261221/arm64"
root="$base/qualification-retry-20261221"
python3.12 -OBS operand_proofs.py --run-writes --packet "$packet" --arm "$arm" \
  --root "$root" --out "$out" --lean-bin "$leanbin"
python3.12 -OBS operand_proofs.py --run-writes --packet "$packet" --arm "$arm" \
  --root "$root" --archive "$out"
```

The expected SHA-256 of `report.json` is
`e6f53d71a6b59b977ebcc0ce66e045a1eb2d37ee3394778168b1f7553683dbf1`.
