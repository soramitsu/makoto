# ARM64 decoder bodies and normal helper traces

[Condition.retail](ConditionTrajectory.lean) gives the return address, the
96 result bytes, the checked million-row computation and preservation
outside the reserved area after 20,069,979 steps. It evaluates either
guarded decoder projection from the boot state of the
[retail proof](retail-trajectory.md). Its `everyStep` theorem gives a
common execution request, a supported operation, the projected effect,
load and store confinement and a nonempty tree of helper calls for
each retired instruction.

[Prefix.arbitrary](ConditionPrefix.lean) compares the two projected
machines and the independent interpreter for any initial flat state
and finite budget. The comparison stops before the first missing fetch,
unrecognized address and word pair, or unsuccessful effect. It gives
the same ordered effects, stopping state and reason. The ordinary
machine, without that coverage test, reaches the stopping state in
exactly the reported number of successful steps. This remains true
even if a store modifies subsequent code.

[Prefix.covered](ConditionCoverage.lean) gives a step-by-step witness
for that entire prefix. Every successful state transition has the same
live request for both origins. Any common valuation and guard choices
produce equal nonempty event traces with the projected read and write
totals. For a branch, interpreting the instantiated events also yields
the actual effect. These conclusions apply to the initial state and
each successive committed state, including the step leaving coverage.

The [memory extension](memory-calls.md) executes the projected
inner transfers. The [combined replay](branch-helpers.md) uses those
transfers together with the branch helper for every next PC. It also
tracks a difference between the branch registers at the two Sail pins.

## Reproduce

Use the pinned Lean 4.30.0 installation, jq and Kamotsu built from this
checkout. Set `KAMOTSU` if it is outside `PATH`. Set `bundle` to
the unpacked evidence directory and `LEAN_BIN` to the directory containing
`lean` and `leanchecker`. From the repository root run

```sh
d=formal/native/reconciliation
sh "$d/decode_bodies.sh" --bundle "$bundle/trajectory.json" \
  --bodies "$bundle/bodies.json" --effects "$bundle/effects.json" \
  --lean-bin "$LEAN_BIN" --jobs 3
LEAN_BIN="$LEAN_BIN" MAKOTO_TEST_CORRESPONDENCE="$bundle" \
  sh "$d/decode_bodies.sh" --reader-controls
```

The first command authenticates all source bytes before compilation.
The [driver](decode_bodies.sh) checks the transitive closure of 809
modules and all 4,726 dependency reports. It uses a fresh directory
and ignores archived object files. `--sources-only` authenticates inputs
without claiming that any proof has run.

| Input | Modules | SHA-256 |
| --- | ---: | --- |
| `trajectory.json` | 754 | `53bc0bbda61489ad920295506c85890337d2f6d35ea421e3bba108f8d166c08b` |
| [Direct handlers](trajectory.sh) | 12 | `3f4129273d6f5b931a43ed3116a10109eb9d770be325fc93d3abe749be0b2d62` |
| `bodies.json` | 21 | `03a122631f4273a3f264a54cc119448675d3a88a915f05695dab22e4e3425be8` |
| `effects.json` | 22 | `701ab39c8482027a906ba924a10b802cd64479387a1b6b704928a9b05d53648f` |

To regenerate the two extensions from the actual source and C bytes, use
the [pinned model paths](carry-body.md#reproduction). The
qualification used Z3 5.5.0. The driver needs the `z3` command of that
version, or its path in `Z3`. Choose new output files. Add the
[adder](carry-body.md), [register](register-body.md) and
[scratch](body-scratch.md) commands for their separate controls.

```sh
work=$(mktemp -d)
sh "$d/decode_bodies.sh" --bundle "$bundle/trajectory.json" \
  --sail "$src/instrs64.sail" --snapshot "$snapshot" \
  --bodies "$work/bodies.json" --effects "$work/effects.json" \
  --observations "$work/observations.json" --controls --sources-only
cmp "$work/bodies.json" "$bundle/bodies.json"
cmp "$work/effects.json" "$bundle/effects.json"
cmp "$work/observations.json" "$bundle/arm64/observations.json"
```

## Local decoder checks

Run `sh formal/native/reconciliation/decode_programs/test.sh` with
`jq`, `shasum` and Kamotsu built from this checkout. The
[decoder exporter](decode_programs/src/main.mkt) takes grouped masks in
declaration order. Its `select` mode extracts fields from the first match.
The host passes each complete Sail and C parse tree to the
[path reader](decode_programs/src/paths.mkt). The `paths` mode follows
each language’s own control flow, checks the two execution requests,
and returns both sets of conditions, terms and evaluated outputs for
`collect`. The exporter retains each distinct condition and path in order,
requires every requested decoder and execution target, and checks each
observed input for exactly one matching path on each side. It instantiates
every matching output before emitting the request table. The `render` mode
generates blocks of eight definitions in numeric tag order. Only typed terms
over positional fields and natural literals enter the Lean output.

The [production target order](decode_programs/targets.json) is the list
called `decode_export.ROUTINES` in the archived `BodyPlan` comment, expanded
to full function names. The fixture assigns a single local target for four
conditional branches. It checks both signs, repeated guards, overlapping
masks, nine unsorted definitions and all arithmetic operators. The
[enumeration order](decode_programs/enums.json) preserves the 29 private
codes described in `BodyPlan`. The path fixtures include two primitives
tested in isolation for a separate no-fold model. Production enables
them only after the [no-fold checks](reader_checks/README.md) authenticate
the model and verify the helper bodies and runtime. The local test rejects
35 exporter edits, 12 mutation schedule edits and 19 path edits.

During the port, 600 synthetic words selected 155 decoder pairs in the
pinned Sail and generated C and reached all 35 target names. The 270 Sail
and 289 C formulas, requests and 21 Lean modules matched the original
export byte for byte. Lean 4.30 evaluated both projections for each word.
A separate comparison of six positional inputs per decoder matched
584 successes and 346 refusals. The no-fold archive was unavailable
for this comparison. These tests run independently of the 971-site retail
trajectory. Reproduce the retail checks with the authenticated inputs above.

## Local condition checks

Run `sh formal/native/reconciliation/condition_programs/test.sh` with
`jq`, `shasum` and Kamotsu built from this checkout. The synthetic
trees exercise the exported step lists, Lean rendering, local type
checks and label substitutions. The test rejects 39 storage type
changes and 16 structural edits.

The [condition reader](condition_programs/src/main.mkt) selects both
`ConditionHolds` definitions from authenticated inputs, applies the
[six source edits](condition_programs/edits.json) and normalizes the
definitions for the [shared parser](../../../std/sail_syntax.spec.mkt).
It then projects the original and changed trees into Lean. The execution
audit uses the same reader to rename the 39 locals and two labels of its
later model before independently checking the correspondence.

During the port, both Lean exports for the pinned model matched the
original bytes. Lean 4.30 rechecked the two programs on all 256 inputs
and the six disagreement witnesses. The comparison also covered 78
declaration substitutions and omissions, 200 changed jump targets and
46 return expressions. These checks use the model in isolation.

## Local term checks

Run `sh formal/native/reconciliation/effect_terms/test.sh` with
`jq`, `shasum` and Kamotsu built from this checkout. The fixtures use
37 synthetic requests against all 35 source and generated routine pairs.
They cover 50 paths, all 33 helper names and 13 expression patterns.
The test compares the original reader's observations and all nine
generated Lean modules byte for byte. It also checks a high-bit product,
separate slots for repeated equal lanes and 27 malformed inputs.
The [lane fixture](effect_terms/lanes.json) uses independent vector
seeds to check abstraction. Only the high-bit example is rendered as an
equality in that fixture.

The [execution reader](body_execution/README.md) records the original Z3
expression DAG for both executions of a path. Each node carries its sort
identity, bit width, operation, declaration identity, data and ordered
child indices. The identities are local to a single observation. The native `observe` mode
compares guards, argument sorts, event order, literal values and both
successors of each decision. Shared terms become inputs before rewriting.
The `modules` mode checks operator declarations, emits the argument proofs
and reuses identical subtrees within each routine's table. Full production
also checks the event inventory against the solver run and requires all
1,469 differences and 15 patterns.

## What the readers actually compare

The input words come from the authenticated trajectory. The
[original clause audit](sail_arguments/README.md) compares generated and
source dispatch tables, fields, priorities and extra guards. Seventeen
words match multiple ordinary masks. Their first match determines
the selected handler. No reached word uses a reserved-group clause
or a clause with an unmodeled guard.

1. [Separate grammars](../../../std/sail_syntax.spec.mkt) parse complete definitions.
   [Normal path extraction](decode_programs/src/paths.mkt) follows Sail branches and
   matches or generated C tests, labels and jumps. It records the
   conditions and the arithmetic on the original fields. It rejects
   backward decoder jumps, missing assignments, unknown operations and
   unexpected return values. The register extension and shift tags in
   this representation identify UXTX and LSL by private codes.
2. For 62 pairs of reached decoders the [exporter](decode_programs/src/main.mkt)
   obtained 76 Sail and 79 C guarded expressions. Each input matches
   exactly one per side and reproduces its complete live request.
   The two unused FMOV arguments are excluded only for the reached
   floating-to-integer move. The reader requires explicit initialization
   of the C rounding operand and the expected unused Boolean.
3. [BodySites](BodySites.lean) evaluates both sets of conditions on
   decoded fields, checks the same successful execution request at all
   971 sites and recovers the existing [operation plans](BodyPlan.lean).
   Neither failed decoding nor two absent actions can establish the
   result. The [adder proof](CarryBodySites.lean) and
   [flag-test proof](ConditionSites.lean) replace the manual computations
   at the corresponding operations. [ConditionProof](ConditionProof.lean)
   checks all 256 inputs to each extracted decision program. The
   [reader](condition_programs/src/main.mkt) exports 28 Sail steps and 142 C steps
   including forward jumps. Six deliberately changed programs produce
   kernel-checked disagreements.
4. The [execution reader](body_execution/README.md) compares 35 pairs of
   `execute_*` definitions on 808 distinct argument lists. Across
   1,455 symbolic paths it compares 6,871 ordered events, including
   345 writes to the status flags and branch-type state. These counts
   describe the audit, not dynamic frequencies. The reader considers
   both outcomes of symbolic guards, including LSE2 and endianness.
   Corresponding reads and helper calls receive fresh replies by event
   position. Initial undefined vector values are independent. An
   unmatched event or a solver result other than equality or a proved
   unsatisfiable difference fails the audit.
5. The [term exporter](effect_terms/src/main.mkt) compares guards after the
   execution reader simplifies them. It records each difference between
   corresponding argument expressions before solver simplification. It found 1,469
   occurrences of 15 bit-vector identities. Lean checks the raw
   differing calculations for arbitrary shared subexpressions,
   including flag extraction, 64-bit masking and replacement of
   complete SIMD vectors with unrelated initial contents.
   [EffectLogic](EffectLogic.lean) proves equality of the resulting
   nonempty event lists for every shared choice sequence and every
   valuation of the abstract slots. [EffectTrajectory](EffectTrajectory.lean)
   connects the tree lookup to the request at every modeled step.

For the 116 control-transfer sites, [BranchCalls.sites](ConditionBranches.lean)
checks the actual shapes of the generated event trees, instantiates the
guard and target slots and recovers the next PC and link-register writes
from the ordered events. It checks the branch-type event on return. The
flat state has no separate branch-type field. Interpreting its return
as a hardware read requires a link value that fits in 64 bits.

[Transfers.everyStep](ConditionTransfers.lean) counts bytes read and
bytes written separately on every path through each of the 808 trees.
For every retired instruction the totals match the actual transfer in
the projected effect for any valuation of the slots. In particular the
paired and split memory paths agree on both totals. The count omits
instruction fetch and internal accesses by helpers. It does not by
itself identify the addresses or transferred values.

The [Makoto condition reader](condition_programs/src/main.mkt) checks all 39 local C types
before projecting the declarations into the untyped instruction list.
For example, changing the selector `zgaz33220` to `bool` would turn case
2 into case 1. With flags 8 and condition 4 that changes the result.
The controls reject a type substitution at each declaration. This check
is specific to the pinned body.

The [22 other mutations](decode_programs/edits.json) alter actual definitions.
The native `controls` mode selects the first observed request satisfying
each operand predicate, edits only the first matching source occurrence,
and supplies the pair and its input to the original independent readers.
The local test checks this selection on repeated patterns and refuses
incomplete schedules, missing requests and ineffective edits.
They include stale tuple reads, swapped bit masks, an omitted rounding
assignment, altered signed offsets, wrong flag registers, a shift by
64, changed branch destinations, carry inputs and SIMD predicates.
The [portable tests](reader_checks/README.md) cover changed bundles, overlapping
guards, failed returns, missing fields, malformed files and three false
Lean claims. Run `sh "$d/reader_checks/test.sh"` for the synthetic
observations without Lean or the archive.

## Limits and first open cases

[ConditionCensus](ConditionCensus.lean) checks 1,057 successor entries,
including both choices at 86 conditional branches. There are five
register-dependent returns and 71 direct exits to 15 addresses
outside the inventory. Sixty-eight are branch targets and three are
fallthroughs. [Prefix.last](ConditionCoverage.lean) proves that if a
nonempty prefix ends at an outside PC, that PC is one of the 15 addresses
or the final step returns to the previous link-register value. An altered
instruction at an internal address is a separate reason to stop. The
result leaves open which exits are feasible for valid inputs. Extending the workload theorem
requires proving each outside edge unreachable or checking the additional
code and its callees.

The readers, path extraction, native model identities, primitive
arithmetic contracts, symbolic simplification and the binding of common
terms and branch choices to the emitted trees remain trusted. The
ordered-call proof compares the extracted trees under common inputs.
It does not establish that the real helpers supply these inputs or
implement the projected updates. [ConditionTrajectory](ConditionTrajectory.lean)
uses an explicit machine projection for register, memory and control
effects. Its state excludes numerous architectural and runtime fields.

The results assume normal helper returns, disabled sampling and GCS,
successful scratch management and the documented in-place operations.
They leave the full Sail semantics, C object model, helper
implementations, observer completeness, pointer lifetimes, exceptions,
resource failures, loader and arbitrary-input result theorem open.
The qualification remains at S0.
