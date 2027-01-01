# SVE integer operations that write a Z register

The [body qualification](effect_vector.sh) covers 281 targets beyond
the [pattern-count proof](inner-effects.md). The scope includes integer
multiply and accumulate, widening and narrowing transfers, immediate
shifts, arithmetic, saturation and predicated logical operations.

| Family | Targets | Static calls | Argument positions |
|---|---:|---:|---:|
| Without a predicate | 187 | 1,070 | 6,045 |
| With a predicate | 94 | 605 | 3,195 |
| Total | 281 | 1,675 | 9,240 |

All five supported vector lengths occur at 335 calls each. The sites
reference 340 different operand programs. The ordinary-operand proof
was complete for 1,110 of these calls. The other 565 use the later
[invocation proof](InnerInvocation.lean). The same invocation theorem
provides the actual arguments for both groups.

## What is proved

[VectorEffectCompletion.lean](VectorEffectCompletion.lean) proves
`NiuePay.VectorEffect.reached` for any generated decoder reaching a
call with a binding at its exact ordered position. The theorem uses
the same instruction, input and early event state on the source side.
It obtains the decoder, target and local call index, the program index
and actual argument vector with the target's arity. It uses the
[entry conditions](InnerEntry.lean) of the decoder theorem.

With a common architectural access input and SVE or SME available,
the [access proof](inner-enable.md) supplies the ordinary decision
or trap on both sides. Exception entry remains a supplied function of
the request and projected state. On normal return the theorem compares
the complete X, Z, P and NZCV projection. All 1,675 callers check the
pending flag. Ordered return summaries prove that the projected
result and flag survive the generated cleanup, taking destruction as
the identity on this projection.

[VectorEffect.lean](VectorEffect.lean) models the generated loop with
a mutable temporary and the Sail computation by an expression at each
index. A temporary may initially contain the old destination, or it
may be undefined. In the second case the generated certificate checks
the lane expression is independent of the old contents. The loop
proof handles distinct initial scratch values. Register sources are
read from the state before the write, including when sources alias
the destination. Lane extraction, integer interpretation, modular
arithmetic, saturation and packing use [the existing identities](InnerEffects.lean).
The resulting Z write preserves the upper bits when the lane widths
cover VL exactly. As in the count proof this takes a permitted Sail
choice for `Unpredictable_SVEZEROUPPER`.

## Binding and assumptions

The [Sail reader](vector_reader/src/projection.mkt) and
[C transfer machine](vector_reader/src/machine.mkt) extract operands and
branches independently in Makoto. The Sail pass reads expressions, assignments,
slice bounds, the single increasing loop and conditional register
reads. The repaired C pass checks the ABI, access call and exception
edge. It follows forward branches and proves the shape of the one
loop by evaluating one symbolic iteration. The back edge invalidates
all other loop-written scratch values. Both readers split on every
distinct symbolic test. They must agree on the test tree, register
reads, initialization, bound, update and final write. The 51,819
flattened C statements produced 590 normal symbolic paths. The
[lowering](vector_projection/src/main.mkt) accepts same-lane dependencies
and groups half-width stores into a single output cell. The
[Lean emitter](vector_tables/src/main.mkt) checks equality of both terms
and binds them by ordered decoder label, program, arity and return
mode. The 281 targets use 207 distinct plans.

The [range pass](vector_projection/src/main.mkt) checks 4,480 occurrences of
machine-integer arithmetic and narrowing by signed interval bounds,
including conversions of doubled and multiplied values. The pass
checks 320,199 placements of lane index expressions over the admissible
sizes, selections, parities and lengths. These counts include repeated
work on distinct paths. The tests reject 1,052 changed projections
and six false Lean propositions.

The common [C syntax reader](helper_syntax/src/main.mkt), Makoto transfer
readers, range checks, expression translation and binding to the raw
model are trusted. The comparison concerns well-typed
calls in the source domains, a stable CurrentVL equal to argument
zero, and matching architectural observations. It assumes the
register, predicate, conversion, shift, reversal, polynomial and
arithmetic primitives implement the indicated operations, including
valid subword widths, shift amounts and exact bit-vector lengths.
In particular the reversal subword must divide the element size.
The total Lean functions do not establish validity of malformed
inputs. Successful temporary allocation, pointer and alias safety,
GMP semantics and projection-preserving destruction remain external.
The compared effect ends at the selected caller. Instruction fetch,
unrelated execution targets and general exception entry still need
their own proofs.

The direct single-loop filter first finds 302 candidates. The explicit
`deferred` list in the [plan](effect_vectors/plan.json) leaves 21 for later work, including
division through real arithmetic, some assertions, different loop
bounds and forms of copying and moving between register classes.
This filter covers a subset of the execution inventory.

## Local reader checks

Run `sh formal/native/reconciliation/helper_syntax/test.sh` and
`sh formal/native/reconciliation/vector_reader/test.sh` with a
Kamotsu built from this checkout. The first command checks 22
generated C fragments and 49 refusals. The C grammar resolves labels
and lowers each conditional to a forward test and jump. It admits
backward jumps only to loop-start labels. The second command checks
both transfer readers. The synthetic single-loop examples
compare both independently computed decision trees and check digests
of the original readers' complete outputs, including C costs and
narrowing sites. Controls cover loop structure, register access,
argument order, expressions, branches and invalid stores. The readers
refuse an eighth distinct guard along a path. The Sail grammar accepts
ASCII identifiers and at most 128 levels of nested statements and
expressions. The local examples do not require the pinned model packet
and cannot reproduce its population counts.

## Whole-object checks

The [native trials](predicate_trials/src/projected.mkt) interpret the
projected source terms in Makoto. The [observation checker](vector_tables/src/main.mkt)
compares the results with the pinned generated object across 27,540 complete 2,048-bit
destinations, including untouched high bits, with six samples per
admitted size and length. The driver checks the other Z registers,
all P registers, the general-purpose registers, PSTATE, SP_EL0, PC,
the current vector length, unit return and pending flag. Samples
include aliases, boundary values and active, inactive and mixed
predicate masks. The callee input matrix can exercise parameter
choices that a particular decoder never emits.

With CPTR_EL3.EZ cleared at VL 128, 281 forked callee executions and
a direct enable check agree on the observed exception, syndrome
`0x66000000` and EL3 fields. This tests a single disabled configuration.
Five controls change result bytes, omit a record or alter a trap
record. The trials are finite observations under the native runtime.

## Replay

From the repository root, use the corresponding qualification
directories, a Lean 4.30.0 binary directory, GMP installation and
the rebuilt pinned `armv9.o`. Use two new output directories.

```sh
ulimit -S -s 65520
q=target/services-02
d=formal/native/reconciliation
packet="$q/qualification-sail-20261221"
arm="$q/qualification-dispatch-20261221/arm64"
root="$q/qualification-retry-20261221"
operands="$q/qualification-operands-20261221"
inner="$q/qualification-inner-20261221"
sh "$d/effect_vector.sh" --packet "$packet" --arm "$arm" \
  --root "$root" --operands "$operands" --inner "$inner" \
  --lean-bin "$leanbin" --jobs 2 --out "$proofdir"
sh "$d/effect_vector.sh" --run-trials --packet "$packet" --arm "$arm" \
  --vector "$proofdir" --object "$object" --gmp "$gmp" --out "$trialsdir"
```

For archived replay, replace `--out` with `--archive` on each command
and omit `--lean-bin`, `--jobs`, `--object` and `--gmp`. The first
archive contains 90 modules and 681 audited declarations. Archive
checking reconstructs the inputs, projections, generated Lean sources,
controls and native expectations against pinned reports. Fresh
checking runs Lean and `leanchecker`, or rebuilds and executes the
native driver, respectively.
