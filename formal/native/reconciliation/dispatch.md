# All instruction dispatch tables in the Arm 9.4 model

The Sail 0.19 build from the [regeneration run](regenerated-run.md)
disagrees with its input program. A reset image and an ordinary T16
instruction expose the discrepancy. See the [reset traces](thumb-reset.md)
and the [compiler experiment](runtime-reads.md). The result below is
about the instruction selectors and the calls they make.

## Proof boundary

[The Makoto reader](dispatch_clauses/README.md) consumes the scattered Sail clauses.
[The independent C reader](dispatch_decode/README.md) consumes the generated
tokens. They extract the
four entry modes A64, A32, T32 and T16, including SVE and SME routes.
All 19 groups and 3,939 numbered clauses are represented in order.
The two tables carry their own predicates, argument extractions,
exception tests, miss behavior and target names. The C reader checks
label use, tests of the exception flag, global scratch-cell lifetimes
and whether a name is shared with another procedure. Both readers
and their model of primitive operations are trusted.

The [Makoto comparison](dispatch_tables/src/comparison.mkt) checks
the ordered tests, fields, locations and destinations. The [Lean
generator](dispatch_tables/src/lean.mkt) retains the original rows on
both sides of the comparison. The [forced exception and handler
checks](dispatch_tables/src/inventory.mkt) compute the tags and retail
symbols. The [mutation checks](dispatch_tables/src/changes.mkt)
isolate and change individual definitions for independent re-reading.

[Dispatch.lean](Dispatch.lean) establishes the bit extractions,
negative tests, ordering, signed `SEE` comparisons and field transfers.
The selector proof checks when the C backend can omit the final guard.
The generated `NiuePay.Dispatch.decode_eq` theorem quantifies over instruction inputs
and incoming signed `SEE`. A selected clause updates `SEE` before any
local exception or handler invocation. The invocation carries the
generated function symbol and the entire ordered list of actuals.
The [exception proof](DispatchExceptions.lean) shows that the initial
guards determine the tested bits at each post-match exception site.
Twenty-six clauses always raise an exception on a match. The released
dispatch has 3,913 reachable handler targets in the probe set.

The [wrapper bridge](DispatchLink.lean) connects exception classes
and handler calls to the retry and fetch interpreter. `through_handlers`
requires its path condition on the unmodified C. The
[private two-edit proof](DispatchRepaired.lean) discharges the path
restriction for the revised wrapper, with a common stateful interpretation
of all unproved calls. Neither proof establishes the semantics of the
remaining handler bodies, the C memory model, GMP internals or host I/O.
See [wrapper evidence](top-control.md) and [security-state evidence](ARM-SECURITY.md).

## Measured coverage

| Check | Observed |
| --- | ---: |
| Ordered handler arguments | 21,597 |
| Managed scratch integers in dispatch | 7,878 |
| Negative guard tests | 301 |
| Post-match tests | 301 |
| Bits checked within those tests | 1,626 |
| Handler calls followed by an exception check | 3,830 |
| Direct returns after a call | 109 |
| Corruption controls | 30 |
| Lean modules checked by both tools | 78 |
| Named theorem dependency checks | 82 |

The [native probe](dispatch_trials/README.md) keeps the C dispatch code, generated
exception helpers and Sail 0.19 integer runtime. Recording functions stand
in for instruction handlers. Each of 73,784 real call observations was
paired with an injected exception, including direct returns. A further
16,725 cases reached a miss across all 19 groups, and 68 reached a
constrained outcome. The 164,361 cases include all 65,536 halfwords,
positive and negative `SEE` values outside the machine integer range
and checks of the exact argument list and updated register.

## Different state representations

[The wrapper simulation](TopRelation.lean) permits different internal
state types. It compares all modeled registers and the signed `SEE`,
and keeps a supplied relation on the two remaining states. On return
it compares both answers, on an exception the tag and payload, and at
an unsupported boundary the reason. These observations are preserved
through writes, tests, nested calls, propagation and PC advances.

[The decoder link](DispatchRelation.lean) reduces the instruction proof
to the calls that can actually be selected. Each body receives the
post-dispatch `SEE`. No implementation theorem is needed for an
unselected target to justify that path. Undefined and constrained
outcomes are handled directly. The remaining external symbols still
require related results. The relation can carry a trace in the two
additional states.

[Composition](TopComposition.lean) fixes the repaired wrapper program
and both complete dispatch tables. It provides a common-handler equality
and a relational result for every finite observation bound. The history
includes the first termination, fault or unsupported boundary, and
resumes only a successful step. The observations theorem compares
projections of auxiliary state that respect the relation. It leaves
handler and runtime refinement open. It does not establish that the
native recording mechanism is complete. [The unmatched reset
cases](dispatch-pending.md) exercise one of the two stock failures
and include reproduction commands for the combined proof.

## Loading the selected decoder's arguments

The [formal parameter reader](dispatch_formals/README.md) pairs all 3,939
function declarations and definitions across Sail and the newly
generated C. It checks the actual call operands against the ordered
parameters in both languages. Of 21,597 C locals used as arguments,
21,039 differ in spelling from the callee's corresponding formal.
Matching by position and checking the slice matters. The 3,906
decoders with data take one to twelve arguments, with widths from
one to 26 bits. The remaining 33 take unit and bind no data. The
reader rejects 22 altered inputs.

[The binding proof](DispatchBindings.lean) evaluates a separate
parameter load for Sail and C. It checks signature length, handler
identity, distinct formal names and exact widths for each row. A
Sail bit vector of the declared width and a C 64-bit unsigned value
each preserve the original natural number. In particular, the
correspondence cannot rely on the same erroneous truncation in both
loads. This is a proof about the projected bindings. It trusts the
reader for the identifier spelling convention, the unit argument
and the correspondence with the program text.

[The generated proof](dispatch_links/src/signatures.mkt) checks each chunk, assembles
all 19 catalogs and specializes `prepared` to the two real decoders.
Every successful dispatch supplies a signature in the selected catalog
and two complete lists of parameter values. [The step proof](BindingStep.lean)
can therefore use an instruction body simulation restricted to these
well-formed entries. This leaves the effects of that body as a premise.

## Retail linkage

[DispatchRetail.lean](DispatchRetail.lean) starts each dispatch with
`SEE = -1` and checks all 971 fixed image sites through the full selector.
The bridge compares the numeric identifier and C symbol with the
62 decoder projections. Thirty-five execution bodies implement the
projected transfers. The result reuses the earlier
[body trajectory](BodyTrajectory.lean) with its 20,069,979 transitions,
96 result bytes, terminal PC `0x340000000` and memory frame condition.
The entire claim still depends on that model's initial state, instruction
and memory projections. Arbitrary code, native loads and the system
loader remain outside the theorem.

## Reproduction

With Kamotsu built from this checkout, run the [Sail reader](dispatch_clauses/README.md),
[C reader](dispatch_decode/README.md),
[table comparison](dispatch_tables/README.md), [recording probe](dispatch_trials/README.md),
[signature](dispatch_formals/README.md) and [linked proof](dispatch_links/README.md)
regressions before the full packet checks.

```sh
export KAMOTSU="$PWD/target/makoto/bin/kamotsu"
sh formal/native/reconciliation/dispatch_clauses/test.sh
sh formal/native/reconciliation/dispatch_decode/test.sh
sh formal/native/reconciliation/dispatch_tables/test.sh
sh formal/native/reconciliation/dispatch_trials/test.sh
sh formal/native/reconciliation/dispatch_formals/test.sh
sh formal/native/reconciliation/dispatch_links/test.sh
sh formal/native/reconciliation/kernel_bundle/test.sh
```

Set `packet` to the extracted dispatch packet, `prior` to the extracted
`qualification-sail-20261221` inside its `base.zip`, and `field` to
`qualification-field-20261220` inside the latter's `base.zip`.
Use Python 3.12. Lean 4.30.0 and its `leanchecker` belong in `leanbin`.
Set `gmp` to a local GMP installation. Use the Apple C compiler on the
tool path. Set `work` to a fresh directory.

The [Makoto import planner](kernel_bundle/src/main.mkt) stages each
fresh module in a private directory. For dispatch replays, it treats
`Init` and `Std` as toolchain imports and emits each group of ready
modules in alphabetical order. A cycle or a missing local dependency
stops the replay before the first worker starts.

```sh
d=formal/native/reconciliation
python3.12 -OBS "$d/dispatch_audit.py" "$prior" \
  --lean-bin "$leanbin" --gmp "$gmp" --jobs 1 --out "$work/dispatch"
python3.12 -OBS "$d/dispatch_audit.py" --retail --packet "$prior" --bundle "$field" \
  --dispatch "$work/dispatch" --lean-bin "$leanbin" --out "$work/retail"
```

The retail command without `--trusted` builds the 856-module closure.
The recorded incremental run rechecked both new modules using 854
previously checked objects after matching all their source files. To
check the archived data and regenerate inputs without running Lean or C,
use these commands.

```sh
python3.12 -OBS "$d/dispatch_audit.py" "$prior" --archive "$packet/arm64/dispatch"
python3.12 -OBS "$d/dispatch_audit.py" --retail --packet "$prior" --bundle "$field" \
  --dispatch "$packet/arm64/dispatch" --archive "$packet/arm64/retail"
```

For the formal bindings, first reproduce [the compiler run](runtime-reads.md)
and [the joint proof](dispatch-pending.md). The following commands use
the archived emission and parent evidence. The second command rebuilds
the entire closure, including its parent modules. Replace `--lean-bin`,
`--jobs` and `--out` with `--archive "$c/bindings"` for a data check.

```sh
a="$packet/arm64"
c="$a/compiler"
python3.12 -OBS "$d/dispatch_audit.py" --signatures --packet "$prior" \
  --model "$c/fixed/arm-v9.4-a/c/armv9.c" --archive "$c/formals"
if [ "$(uname)" = Darwin ]; then ulimit -S -s 65520; fi
python3.12 -OBS "$d/dispatch_audit.py" --bindings --packet "$prior" --arm "$a" \
  --selection "$c/fixed/dispatch.json" --formals "$c/formals/formals.json" \
  --lean-bin "$leanbin" --jobs 3 --out "$work/bindings"
cmp "$work/bindings/report.json" "$c/bindings/report.json"
```

## From a decoder to an execution routine

The [Makoto call inventory](decoder_edges/src/audit.mkt) reads direct `execute_` references
in the same 3,939 Sail and repaired C decoder bodies. It counts textual
call sites, including repetitions under different case labels. Each
source decoder names one execution routine. Of 2,588 distinct Sail
routines in this inventory, 2,573 remain as separate C definitions.
Every C call has the expected symbol. For 3,908 decoders the ordered
lists match exactly. This is a syntactic check of the named calls.
It does not validate the calculations leading to a call.

The 34 omitted sites have two explanations.

* Thirty decoders end in one of 15 calls that reduce to unit in the
  sequential emulator. The reader checks the actual Sail definition,
  the selected emulator outcome for barriers and the entire generated
  C body including parameter use, guard order, exception jumps, cleanup,
  and assertion and throw locations. Six sites have a direct unit body,
  16 use stubs and three use the stub for clearing a local exclusive
  monitor with processor ID zero. Two use ISB and three use SB. Their
  unit reduction would require a separate justification in a semantics
  that observes barrier events.
* One vector insert decoder has 12 source calls and eight generated
  calls. For a nonnegative lowest-set-bit index, the guard permits
  indices from zero to three, yielding element sizes 8, 16, 32 or 64.
  The omitted 128 and 256 cases each have two index-size variants.
  The proof checks the guarded label calculation. The lowest-set-bit
  computation, dynamic slices, remaining C branch tests and vector
  writes still need a proof.

[The terminal-call proof](DecodeLeaves.lean) compares the exception
semantics of a source sequence with that of the emitted blocks. The
callback state is arbitrary, with Boolean queries returning normally
and an end-of-instruction operation that may raise. The projected
semantics stops at an assertion failure. The reader checks the two
programs against the same guard list. The kernel checks the generic
reduction and the 30 instantiations on that list. Both modules passed
Lean and `leanchecker` with 33 dependency checks. Ten changed C token
sequences were rejected.

[The Makoto source reader](decoder_edges/src/sail.mkt) checks the barrier
instantiation and emulator implementation. The C reader uses
`std::c_tokens::definition_spans` to index complete, disjoint definitions.
[Terminal reductions](decoder_edges/src/leaf.mkt) use
`std::c_tokens::numbered_bindings` to require a consistent one-to-one
renaming of generated temporaries and labels. The [C inventory](compiler_views/README.md) uses numbered pairs to
check the same rule when a projection needs the actual name map.
The Thumb replay pins the earlier readers inside the archive and checks
the current source set separately. The [security replay](ARM-SECURITY.md)
also checks both reader inventories.

The package test uses small C and Sail fixtures. The full replay below
requires the repaired C model pinned in the archive. On a private model
with the recorded instruction locations restored, both readers produced
the same cases and report, including the hash of that private model.
Both rejected it against the archive pin.

```sh
sh "$d/decoder_edges/test.sh"
python3.12 -OBS "$d/terminal_boot.py" --edges --packet "$prior" \
  --model "$c/fixed/arm-v9.4-a/c/armv9.c" --formals "$c/formals/formals.json" \
  --lean-bin "$leanbin" --out "$work/edges"
cmp "$work/edges/report.json" "$c/edges/report.json"
```
