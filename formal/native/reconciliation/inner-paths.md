# Repaired decoder paths and selected SVE executions

This audit uses the repaired Armv9.4-A model. [The earlier operand
audit](execution-sites.md) measured static arguments. Here the starting
point is the **inner decoder entry**, with a common instruction word,
the matching decoded fields, architectural inputs and a clear exception
flag. An opcode need not reach any execution routine. Unsupported
features, failed conditions, early exceptions and wildcard defaults
matter before comparing the arguments.

## What was compared

| Projection | Checked inventory |
| --- | ---: |
| Inner decoders with surviving calls | 3,909 |
| Early events before selection | 7,348 |
| Explicit throws in C | 6,082 |
| Assertions in C | 875 |
| Execution calls | 11,235 |
| Calls with immediate pending checks | 10,837 |
| Other calls with transitive flag checks | 398 |
| Selected execution effects in this family | 64 targets at 176 calls |

### Early events

[The reader](inner_events/README.md) checks the field order and widths, ordered
source calls, C targets and argument names against the earlier packet.
[Predicate reconstruction](predicate_terms/README.md) follows a C temporary
back to the write at the point of the test. It compares the Sail
operators and operands, including constraint replies from distinct
shadowing assignments. It expands conditional writes, bit extractions,
range and set predicates and inlined local definitions. Unsigned
constants, enum tags and placeholders for unspecified values follow
the [write model](execution-writes.md).

[The ordered projection](decoder_paths/README.md) has 3,421 shared expression
nodes. Its 7,348 early events include 4,640 Undefined, 809 Unpredictable
and 633 See throws, 742 assertions, 413 EndOfInstruction calls, three
Unreachable calls, 20 writes to BTypeCompatible and 88 calls to other
helpers. The 133 additional assertions are 75 preconditions at selected
calls and 58 unreachable default cases. [The length audit](inner-lengths.md)
handles the latter and the pruned element-size cases in INS. The 48
missing Undefined throws are on the false edge of the pinned
`HaveFP16Ext() = true`. For the 51 omitted final match tests the reader
enumerates the entire scrutinee width and checks coverage by the
preceding cases and final pattern. These are instance checks in Python.

[InnerPaths.lean](InnerPaths.lean) interprets an event list twice.
One interpreter returns directly at the first exception. The other
uses an explicit pending slot. The proof compares short-circuit tests,
the first failing assertion or throw, locations, payloads, updates
before a fault and the successful continuation. The early and selected
assertions use the same instruction word and read interface. The
[generated inventory](decoder_paths/README.md) checks the decoder, event and
selected-assertion counts. It records test references, source and C
line indices in the normalized bodies, and the exact error spans.
The source and C spellings are translated to a common event language
by the reader. Lean does not parse either original language.

### Independent control-flow check

[The graph reader](decoder_flow/README.md) traverses 894,259 normalized C lines
including 39,457 conditional branches and 52,995 direct jumps. It
resolves labels and braces separately from the lexical guard stack.
Each conditional gets a Boolean variable at its statement position.
Using independent values even for related branch sites includes the
valuations produced by the actual tests. The reader checks all of the
following using ordered Boolean decision diagrams.

* Each of the 18,716 tracked event sites is reached exactly on its
  lexical path intersected with the still-live paths. Direct throws
  and pending edges remove paths from the live set.
* No execution invocation reaches another event. Every one of the
  20,180 `sail_match_failure` statements has empty incoming reachability.
* At each decoder's two returns the partitions are disjoint,
  exhaustive and exactly the ordinary and pending paths. This check
  follows assertions and external calls only when they return. A
  failing assertion terminates at the event in the early model.

[InnerFlow.lean](InnerFlow.lean) proves the general forward recurrence
and Boolean reduction laws. The reader checks the concrete graph
instances, storing a digest of the diagram nodes for each decoder.
Its six negative controls change a failure edge, jump, exception exit,
pending check, return and lexical predicate. The Makoto graph reader and the host extraction of its inputs remain
trusted for the connection to the source and compiled models.

### Returns and observations

[The exit reader](decoder_exits/README.md) checks every exception constructor,
argument, copy, pending write, source location, destructor and transfer
to the exceptional return. It also checks the 501 immediate helper
exception edges. The 398 execution calls without a check lead to 199
entry points and 740 transitively reached definitions. Including
other decoder calls outside the pending checks gives a closure of
872 generated definitions without a direct flag reference. The report
lists the external names. [InnerReturns.lean](InnerReturns.lean)
proves preservation along finite calls in this graph under the
runtime contract. The 261 distinct return summaries cover checked
exits or a bounded graph entry and the ordinary control and cleanup
steps. This requires the extracted direct-call graph to be complete,
no flag aliasing, runtime calls that preserve the flag, and destructors
that preserve the observable projection. It makes no lifetime or
termination claim for the callees.

[The observation reader](observations/README.md) binds all 71 direct feature
wrappers in the tests to 70 feature indices using the [feature-bank
proof](feature-bank.md). It checks six control-register field getters,
EL0 through EL3 and the emitted choice `Constraint_NONE` for seven
classes of unpredictable behavior. This is an allowed source choice.
It also checks the three ordered Undefined tests of CheckMOPSEnabled
used by 40 decoders. [InnerObserve.lean](InnerObserve.lean) supplies
the corresponding reads and helper result. The other 48 sites are
[27 SIMD expansions](inner-expand.md), [11 bit mask requests](inner-masks.md)
and [ten system checks and traps](inner-system.md). The observation
table lists 19 other read names, including status, security state,
IT, bit scans and the two branch compatibility predicates.

### All helper requests

[The request reader](request_sites/README.md) matches the complete argument
lists at 88 helper events across 86 decoders, with 196 argument
expressions. Matching a name alone would conflate repeated events.
[The lookup proof](InnerLocations.lean) pairs the actual 3,909 decoder
headers with the actual early paths, recomputes the ordered list of
decoder, helper and local event identifiers and checks equality to
the request list. It derives successful lookup for each helper event
and the argument shape or defined system transfer for each site.

[The composed machine](InnerHandlers.lean) uses the 40 MOPS guards,
both expansion and mask responses and the system transfers at their
respective sites. It derives `Implements`. A passing action can update
branch compatibility or the pending branch type. On a fault the
terminal transfer can replace the whole state.

[InnerRealized.lean](InnerRealized.lean) separates these writable fields
from the read bank. It proves the bank is preserved on every successful
early action. Thus a guard recomputed after such an action gives the
same answer as at entry. The generated pending-flag machine matches
the source with cached reads. Both projections select the same
continuation, including the pending exception and projected state.
This result requires that the separate read bank faithfully represents
all observations used in the real decoder, with consistent opcode,
condition flags, feature values, lengths and system fields. It still
uses common terminal handlers for architectural exception entry and
transaction rollback.

### Execution boundary

[InnerChain.calls](InnerChain.lean) combines the ordered event result
and [decoder selection](inner-join.md) with the original ordered site.
The [plain proof](inner-join.md) covers 10,495 calls. The
[guarded](inner-guarded.md), [builtin](inner-builtin.md) and
[reply](inner-replies.md) proofs cover another 71, 330 and 339. Of
the resulting 11,235 sites, 11,063 need no extra argument condition.
The early path and passed gate supply 104 conditions. SIMD and mask
results supply five and 27 respectively.
[Concrete primitives](inner-primitive.md) supply the 12 five-bit
scans and the architectural condition for the 24 Thumb IT sites.
These groups partition the sites. They do not count executions.

[InnerCoverage.lean](InnerCoverage.lean) recovers a proof ticket for
every local ordinal of every decoder. The [generator](site_tables/src/main.mkt)
packs the plain verdicts into two bit sets. Lean checks the unpacked
lists, the full order of gate and program indices, and the decoder
name, ordinal and path code at each nonplain ticket. Grouping by
program still permits several different paths to use one program.

[InnerEntry.lean](InnerEntry.lean) installs the five-bit scan in the
test evaluator and derives the required gate conditions from a selected
call. The [expansion](InnerExpandRealized.lean) and [mask](InnerMaskRealized.lean)
lemmas supply their respective conditions in the same installed machine.
[InnerInvocation.arguments](InnerInvocation.lean) quantifies over any
index below 3,909, input environment, initial and resulting stores and
selected ordinal. Starting from a reached C call in `InnerEntry.run` it
derives the source call, the indexed label, `OperandSites.atCall` and
the complete common argument vector in order. `reverse` starts from
a source call with the same choices. There is no separate call-site
availability assumption. This covers all 11,235 entries of the
74,449-position table. The proof does not imply that each entry
is reachable. The T16 premise is conditional on membership in the
24 names requiring IT support. It requires a successful T16 fetch
projection with the same word and preserved nRW.

The final [invocation replay](site_tables/README.md) checks 81 modules,
633 declarations and seven false propositions. Every Lean statement
uses the normalized projections and shared architectural inputs.
Agreement of real state with these inputs is still an external
condition. In particular, a successful replay cannot turn an
allowed Sail value into a universal result for arbitrary choices.

### From an invocation to its caller return

[The return index](exit_index/src/main.mkt) rebuilds the 11,235 return
suffixes in exactly the argument-table order. It checks the decoder,
ordinal, callee and branch kind. The generated `ExitIndex.lookup`
proof gives each label its entry in the 261 distinct summaries.
For every call without an immediate check it also establishes that
the entry points to this label's target in the 872-definition closure.

[InnerCleanup.lean](InnerCleanup.lean) distinguishes projected state
from the stored C state. Dropping a temporary may change private
storage, including a stale exception payload when the flag is clear.
It must preserve the observed state and flag and any live payload.
[InnerCompletion.completion](InnerCompletion.lean) combines the argument
theorem with the selected return suffix. If an implementation refines
its target specification for the arguments and state it receives, the
caller's return still satisfies that specification. In both return
modes the returned pending bit agrees with the observed bit and the
body's final bit. For an unchecked call the graph proves that bit is
clear. This uses the finite execution projection into the closed graph
and preservation by external operations.

`Refines` is an obligation for the selected execution routine, with
no operand or caller proof included. `Tracks` relates finite execution
of a body in the footprint to the actual graph entry. This theorem
leaves callee behavior and possible divergence to their own proofs.
The separate selected-family theorem below has its own state and
return model. The [completion replay](operand_audit/src/main.mkt) checks 84
modules and 644 declarations, including the invocation result, and
three false statements about the return paths.

### Selected execution effects

[InnerSelected.lean](InnerSelected.lean) goes through execution for the
64 decoders calling DecodePredCount. The generated `ChainRows.lean`
checks exact decoder and path table entries and the full ordered list
of 176 effect sites. It derives the call for each of the five legal
vector lengths from the current streaming state. The 36 single-call
decoders use the current length internally. The 28 multiple-call
decoders supply it in the arguments. Both sides use the checked
feature-bank positions for SVE, SME, SEL2 and VHE. Missing features
produce Undefined before the callee. Otherwise the theorem covers
the actual argument rows, [access decision](inner-enable.md),
[packed register and flag effects](inner-effects.md) and normal or
pending return. An architectural trap produces a request whose
exception-entry tag and post-state come from a shared transfer
function. The result assumes consistent registers and architectural
inputs, the specified current lengths and defined runtime behavior.

The other 2,509 targets are outside this composition. Some have
separate, narrower proofs in earlier packets. The observations omit
allocation histories and nonprojected state. Full Sail and C
operational correspondence, complete architectural exception effects,
runtime memory safety, top-level dispatch and arbitrary instruction
traces are still open. The original optimized translation retains its
counterexamples.

## Reproduction

Use `kamotsu` and `makotoc` built from this checkout on PATH. See the
[decoder regression commands](README.md#decoder-and-operand-regressions) for generated inputs.

Use Bash from a restored checkout, Python 3.12, Lean 4.30.0, and the
matching Apple ARM64 Clang and LP64 GMP for the native runs. Set `base`
to the directory holding the four extracted parent folders as shown
in the packet README. Set `leanbin` to the directory containing `lean`
and `leanchecker` and `gmp` to the GMP installation prefix.

```bash
set -e
ulimit -S -s 65520
d=formal/native/reconciliation
packet="$base/qualification-sail-20261221"
arm="$base/qualification-dispatch-20261221/arm64"
prior="$base/qualification-retry-20261221"
operands="$base/qualification-operands-20261221"
work=$(mktemp -d)
common=(--packet "$packet" --arm "$arm" --root "$prior")
check_inner() {
  local name="$1"
  shift
  local runner=("$d/inner_$name.py")
  case "$name" in
    replies) runner=("$d/operand_proofs.py" --run-availability) ;;
    join|plain|guarded|builtin|expand|masks|requests|observe|primitive|system|effects|enable|paths|lengths|returns|flow|chain|selected|invocation) runner=("$d/operand_proofs.py" "--run-$name") ;;
  esac
  python3.12 -OBS "${runner[@]}" "$@" --out "$work/$name" --lean-bin "$leanbin"
}
for family in lengths returns; do
  check_inner "$family" "${common[@]}" --operands "$operands"
done
check_inner paths "${common[@]}" --operands "$operands" --returns "$work/returns" --lengths "$work/lengths"
check_inner flow "${common[@]}" --operands "$operands" --paths "$work/paths"
check_inner observe "${common[@]}" --paths "$work/paths"
check_inner requests "${common[@]}" --operands "$operands" --lengths "$work/lengths" \
  --returns "$work/returns" --paths "$work/paths" --observe "$work/observe"
check_inner join "${common[@]}" --operands "$operands" --lengths "$work/lengths"
check_inner plain "${common[@]}" --operands "$operands" --join "$work/join"
check_inner guarded "${common[@]}" --join "$work/join" --paths "$work/paths" --plain "$work/plain"
early=("${common[@]}" --operands "$operands" --paths "$work/paths")
check_inner builtin "${early[@]}" --guarded "$work/guarded"
check_inner replies "${early[@]}" --guarded "$work/guarded" --builtin "$work/builtin" --plain "$work/plain"
check_inner primitive "${early[@]}" --guarded "$work/guarded" --builtin "$work/builtin" --replies "$work/replies"
check_inner expand "${early[@]}" --requests "$work/requests" --guarded "$work/guarded"
check_inner masks "${early[@]}" --requests "$work/requests"
export KAMOTSU="$PWD/target/makoto/bin/kamotsu"
sh "$d/register_objects.sh" --packet "$packet" --arm "$arm" \
  --gmp "$gmp" --out "$work/objects"
native=(--object "$work/objects/fixed/armv9.o" --gmp "$gmp")
check_inner system "${common[@]}" --operands "$operands" "${native[@]}" --requests "$work/requests"
check_inner effects "${common[@]}" --operands "$operands" "${native[@]}"
check_inner enable "${common[@]}" --operands "$operands" "${native[@]}" --effects "$work/effects"
check_inner chain --join "$work/join" --effects "$work/effects" --paths "$work/paths" --returns "$work/returns"
check_inner selected --packet "$packet" --chain "$work/chain" --observe "$work/observe" --enable "$work/enable"
python3.12 -OBS "$d/operand_proofs.py" --run-realized --out "$work/realized" --lean-bin "$leanbin" \
  --system "$work/system" --masks "$work/masks" --expand "$work/expand" --chain "$work/chain"
check_inner invocation --operands "$operands" --realized "$work/realized" --primitive "$work/primitive" \
  --join "$work/join" --replies "$work/replies"
python3.12 -OBS "$d/operand_proofs.py" --run-completion --out "$work/completion" --lean-bin "$leanbin" \
  --invocation "$work/invocation" --returns "$work/returns" --join "$work/join"
```

For a [matching local checkout](packets/README.md) use
`semantics_packet.py --stage inner` as described in
[the task list](../../../docs/native-proof-tasks.md). The reader
compares the regenerated proof sources, inputs and recorded results
without invoking Lean or executing archived binaries. Each fresh
qualification checks its dependencies again. Counts of Lean modules,
declarations and sites overlap between directories.
