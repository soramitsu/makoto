# ARM execution effects after inner decoding

This audit covers the 2,509 targets left after the [pattern-count
proof](inner-effects.md). It compares the execution programs extracted
from the pinned Armv9.4-A Sail source and the repaired C model. The
[original optimized output](../../../docs/native-proof-tasks.md#arm64-dispatch-and-counterexamples-on-2026-12-21)
still has a reachable counterexample. The assurance stage stays **S0**.

## Populations

The archive's `targets.csv` gives one row per C target. The
[inventory check](effect_index/src/main.mkt) recomputes these rows from
signatures, ordered join labels and the individual family reports.
It checks disjointness and exhaustiveness across the 11,235 calls.
An opcode can return before making any of these calls.

| Additional family evidence | Targets | Calls | C positions |
| --- | ---: | ---: | ---: |
| [Earlier pattern counts](inner-effects.md) | 64 | 176 | 968 |
| [Vector operations](effect-vector.md) | 281 | 1,675 | 9,240 |
| [Predicate operations](effect-predicate.md) | 43 | 215 | 1,590 |
| [Other single loops](effect-remaining.md) | 21 | 120 | 665 |
| [PNEXT search](effect-search.md) | 1 | 5 | 20 |
| [AArch32 data processing](effect-a32.md) | 68 | 146 | 675 |
| [Instrumented memory-loop trials](effect-mops.md) | 4 | 40 | 200 |
| Projected programs without a further family result | 2,091 | 8,858 | 61,091 |
| All targets | 2,573 | 11,235 | 74,449 |

The family results have different hypotheses. The [extension proof](effect-extension.md)
derives the size invariant from reaching each of the 20 calls.
The [selector proof](effect-selectors.md) connects all 25 XAR and
DUPQ calls to arbitrary reached states. Together the two supplements
cover all 120 calls of the deferred vector family. The PNEXT argument tests are exhaustive for the five
sites' domains with one packed register state per vector. The A32
proof distinguishes PC requests, exception-return requests and
ordinary register writes. Its tests isolate the original oversized
shift failure, the separate runtime repair and 28 exception-return
assertion diagnostics. No failed assertion counts as a normal result.

## Local syntax checks

Run `sh formal/native/reconciliation/helper_syntax/test.sh` with a
Kamotsu built from this checkout. The tests compare the original
readers' digests for 22 flattened C instruction streams and 51
structured trees. They also reject 49 malformed helper definitions and
39 malformed execution bodies. These are local grammar fixtures. The
counts below refer to the pinned model.

The [tokenizer](helper_syntax/src/lexer.mkt) preserves complete quoted
strings and treats escaped bytes as literals. The structured parser
uses the two languages' own operator priorities and keeps C labels and
gotos intact. The helper parser resolves its labels and accepts a
backward jump only to a loop header. The parser limits each input to
16 MiB and uses a finite recursion budget. Parse failure stops the
comparison.

## Two comparisons

1. [Syntax](helper_syntax/src/main.mkt) and [control flow](effect_flow/src/main.mkt) give
   933 distinct pairs of graphs over all 2,573 targets. Counting
   instances gives 33,743 nodes including 22,799 visible actions and
   8,268 decisions. The C reader follows labels, jumps and back edges.
   It checks the exit of a pending path and the terminal flag update
   for an explicit throw. The [graph builder](effect_graph.py)
   records 179 operation names with a pending test, rejects inconsistent
   test placement and uses these names as a protocol on the source
   side. The table of helper names and 48 observed store destinations,
   the two omission lists and 68 constant guard reductions are in
   `graph/`. The reductions use Cartesian products of the declared
   finite domains. The [trace theorem](EffectGraph.lean) covers any
   finite prefix under the same decisions and primitive responses.
   It requires unchecked helpers to preserve a clear pending flag.
   It distinguishes successful return, pending return and abort.
2. [Symbolic evaluation](effect_flow/src/dataflow.mkt) compares the values
   behind the actions for the remaining 11,059 calls. It covers 1,157
   SVE, 555 SME, 471 AArch32 and 326 other AArch64 targets. The two
   inputs independently supply arguments, tests, read results, local
   writes, tuple projections, counters, loop-carried values, updated
   lanes, outgoing calls and direct stores. A reference to a helper
   result names its occurrence. The [scope check](effect_scope/src/main.mkt)
   checks 25,061 such uses against their producers' branch conditions
   and active frames. It checks the phase and index of each loop cell
   and matches the visible action set against the first comparison.

The second comparison produces 1,500 distinct pairs and 6,703
expression subtrees. The per-target totals are 21,643 calls, 408
direct reads, 863 direct writes, 104 explicit throws, 5,275 conditional
commands and 3,133 loop commands. They count syntax after substitution.
They are neither dynamic counts nor the node counts of the first
comparison. The [row writer](effect_programs/src/main.mkt) emits both sides,
deduplicates expressions by structure and emits the equality check for
every batch of named pairs. Shared symbolic leaves and command numbers
are interpreted by `values/symbols.json` and `values/actions.json`.

The [formal parameter audit](effect_programs/src/main.mkt) records 46,669 uses
in 806 distinct occurrence lists across the 2,509 targets. Every
formal occurs. Lean proves that a renaming preserving a list fixes
each formal position. The reader also checks that all 33,300 swaps
between parameters of the same ABI type change the occurrence list.
Two such executions can still return the same value.

[EffectProgram.program](EffectProgram.lean) proves semantic transport
for any such statement by induction, including loop flags, parallel
back-edge updates, signed inclusive bounds and early termination.
Conditional expressions evaluate just the selected arm. The model
can include registers, memory, exception payload, local storage and
the trace. It assumes the interpretation of each leaf and operation
commutes with the value projection, and that each primitive, local
update and loop boundary commutes with the state projection. The
generated `verified` theorem instantiates it for every table member.

[EffectExecution.reached](EffectExecution.lean) applies the table to
[InnerCompletion.completion](InnerCompletion.lean). A successful
decoder path supplies the operands and indexed exit. `Implements`
requires the C runtime to realize the extracted C body on those
operands. The theorem derives the corresponding projected Sail result
and caller cleanup. It still requires the entry conditions, a suitable
view of the ABI, the external-step and cleanup laws, and `Tracks` for
the selected target. The [joint replay](operand_audit/src/main.mkt) builds
87 modules and checks 654 declarations, including parent proofs.

The [lookup proof](EffectLookup.lean) and its [table](operand_audit/src/main.mkt)
resolve every decoder in the 3,909-entry inventory. The 64 count
decoders select their indexed `Linked` group. Each other decoder
selects a checked pair for its target. `EffectLookup.dispatch` applies
the result to the reached call. It requires `Realizes` only for the
actual arguments and incoming state. The combined cold replay
checked 89 modules and 660 declarations, including the earlier 87.

## Numeric and loop boundaries

The [runtime audit](word_checks/src/main.mkt) links 353 masked C operations
on 16, 32, 56 and 64 bits to [word lemmas](EffectRuntime.lean).
These prove the effect of the actual mask on addition, subtraction
and complement. The integer round trip requires signed 64-bit range.
The projection records 107,498 conversion visits. A repeated loop
guard can visit the same C instruction twice. Counts alone cannot
check the widths. The audit also rejects each of 2,249 changed
widths where a named producer has a unique literal Sail width.

The [producer check](word_checks/src/main.mkt) walks 4,582 explicit fixed-bit
inputs to small or large bitvectors in 1,610 targets. It compares
each width with the width derived from a declaration, producer,
mask, constant or primitive result contract. The two integer estimate
cases require the earlier 32-bit assertion in the nonfloating arm.
The Lean table proves exact packing and reconstruction at the derived
widths. The lexical producer analysis is trusted. Dynamic conversions,
all reaching definitions in C, expression ranges, alias freedom and
the runtime implementation of the macros still require proofs.

The [signed range check](effect-ranges.md) covers all 16,850
machine integer narrowings in the 2,509 bodies. It records 16,854
visits and proves signed reconstruction for 502 interval trees.
The [caller proof](effect-arguments.md) covers 721 argument positions
outside the finite signature bounds. The native conversion check
covers every interval endpoint. The expression reader, producer
contracts and machine implementation remain in the trust boundary.

The unique SVE `while` becomes a masked finite search with a separate
[ordered first-hit proof](EffectSearch.lean). Four memory-copy and
memory-set bodies use 10 bounded loop commands. The bound for each
is an input. A true guard at the limit emits the dedicated cutoff
action. Use `EffectRuntime.guarded` with the row writer's cutoff ID
to force an abort before dispatching a primitive. `guarded_program`
preserves the comparison, `stop` and `absorbing` show that neither
a following command nor later loop rounds can resume the computation.
The generic `Models` relation on its own permits other interpretations
of action names. Use the guarded interpretation for exhaustion.

The pinned size-choice stubs produce zero. A normally completed
zero-byte iteration cannot discharge strict descent. The program
comparison therefore gives no termination claim for those loops.
A proof of progress needs a positive size bounded by the magnitude
of the remaining count, plus normal completion of the memory access.

The [instrumented trials](effect-mops.md) run eight outer loop bodies
with explicit Main-stage inputs and substituted memory. Of 450
pinned trials, 30 had an empty stage, 252 requested an invalid copy
slice and 168 requested a zero-width store. The harness intercepts
the store before alignment would divide by zero. A disposable
candidate uses one byte per copy and the requested alignment per
store. Its 450 trials recorded 9,030 writes and 1,806 tags. This
choice still needs a proof for stage setup, faults and integration.

## Trusted boundary

The readers and their normalization rules are trusted. They erase
allocation and representation operations, use a matching choice for
undefined data, and interpret integer, bitvector, enum and register
operations with the stated carrier and helper contracts. For example
the generated barrier interface returns unit for an instruction
synchronization barrier. The projection does not compare external
barrier traces. Short-circuit evaluation, casts, discarded local
computations and helper stubs all need justification in the raw
semantics. The comparisons do not establish arbitrary Sail choices,
C definedness, correctness of compilation to the object, general
exception entry or rollback, loader behavior, or whole-machine
equivalence. See the [ARM64 inventory](../../../docs/arm64-qualification-inventory.md)
and the [independent soundness audit](../../../docs/native-proof-soundness.md).

## Reproduction

Use `kamotsu` and `makotoc` built from this checkout on PATH. See the
[decoder regression commands](README.md#decoder-and-operand-regressions) for generated inputs.

To test the graph reader without the archives, run
`sh formal/native/reconciliation/effect_flow/test.sh`. The fixture contains
61 synthetic Sail and C syntax pairs. It checks 33 distinct projections,
guard reductions, exception paths, loop back edges, weighted counts and
the generated Lean source against reference bytes. It also checks
rejection of malformed labels, inconsistent exception tests, invalid
edges and malformed target names. This uses `jq` and `shasum`.
The same command checks seven synthetic bodies per language against
independent reference bytes. Four pairs share the same normalized values,
including predicate search and bounded memory loops. The other bodies cover
pattern matching, finite guards, mask widths, duplicate conversion sites
and a skipped site. Eighteen changes must reject without emitting a partial
batch.

The native `terms-s` and `terms-c` modes take a JSON file containing
`[actions, stores, [[signature, body], ...]]`. Each output row holds the
raw trace, normalized trace, cast records, mask records, narrowing terms,
guard assumptions and visit coverage. The last field counts physical
narrowings and distinct visited sites, then reports whether those sets
coincide. The [range reader](effect_bounds/src/main.mkt) checks each normalized
body against its stored target. The [host](effect_graph.py) separately
walks the C syntax and checks object identity before serialization. The
[native reader](effect_bounds/src/receipt.mkt) compares these counts with
both projections of coverage. These checks cover symbolic computation. They rely on the representation conditions above.

The [normalizer](effect_flow/src/links.mkt) resolves jumps and only
redirects silent choices whose continuations agree. The
[guard evaluator](effect_flow/src/guards.mkt) is shared with the symbolic
comparison. The [row writer](effect_flow/src/rows.mkt) emits the two
graphs independently and assigns operation numbers by byte order.

Run `sh formal/native/reconciliation/effect_scope/test.sh` to check
12 synthetic traces, nine source edits and 38 refusals against the
original reader's results. The `scope` mode takes `[arity, trace]`
rows and reports the counts and action names for each. The `compare`
mode checks both normalized traces for each target, compares its
action names with the graph and returns the call indices, source and
operation counts, cast histogram and masked expressions. Both modes
reject a missing producer even in an unreachable arm. They require
a reachable producer to dominate its uses on every live path.

The [graph host](effect_graph.py) accepts `--run-values` as the first
argument to run the projection, scope, mutation and Lean checks with the
original value report and coverage gates. The integrated correspondence
check uses the same native comparison for its reprojected bodies.

Run `sh formal/native/reconciliation/word_checks/test.sh` to exercise
the mask and width readers without the archives. The fixtures compare
conversion offsets, source types, masks, producer expressions and Lean
output with independent reference bytes. They include ambiguous source
widths, both guarded estimates and 30 refusals. Larger controlled
inputs repeat terms from the small fixtures to check the runtime and
width report formats, including the two required guarded conversions.
Changes to a size helper must preserve the output pointer and the exact
temporary that receives the zero. The reader uses ASCII for generated
identifiers and source offsets.

The [graph host](effect_graph.py) supplies pinned source files and
runs the Lean and archive checks. Pass `--run-runtime` first to obtain
the mask inventory and check each named conversion with a unique
source width, including a changed width. Use `--run-widths` to check
the producer of each explicit conversion against the structured C
syntax. The native reader enforces the population counts before
emitting either report. Both modes use the original [report pins and
false claims](word_checks/proofs.json).

For the full archive run, use a fresh output directory and the five prior packets unpacked
under `base` as described in the review archive. The fresh proof
commands use macOS arm64, Python 3.12 and Lean 4.30.0. Set `leanbin`
to the Lean bin directory.

```bash
set -eu
ulimit -S -s 65520
export LEAN_NUM_THREADS=1
d="$PWD/formal/native/reconciliation"
packet="$base/qualification-sail-20261221"
arm="$base/qualification-dispatch-20261221/arm64"
root="$base/qualification-retry-20261221"
operands="$base/qualification-operands-20261221"
inner="$base/qualification-inner-20261221"
out=$(mktemp -d)
inputs=(--packet "$packet" --arm "$arm" --inner "$inner")
run_proof() {
  local name=$1
  shift
  python3.12 -OBS "$d/effect_$name.py" "$@" --lean-bin "$leanbin" --out "$out/$name"
}
run_proof graph "${inputs[@]}"
python3.12 -OBS "$d/effect_graph.py" --run-values "${inputs[@]}" \
  --graph "$out/graph" --lean-bin "$leanbin" --out "$out/values"
python3.12 -OBS "$d/operand_proofs.py" --run-bindings --arm "$arm" --values "$out/values" \
  --lean-bin "$leanbin" --out "$out/bindings"
python3.12 -OBS "$d/effect_graph.py" --run-runtime "${inputs[@]}" \
  --values "$out/values" --lean-bin "$leanbin" --out "$out/runtime"
python3.12 -OBS "$d/effect_graph.py" --run-widths "${inputs[@]}" \
  --values "$out/values" --runtime "$out/runtime" --lean-bin "$leanbin" --out "$out/widths"
python3.12 -OBS "$d/effect_graph.py" --run-ranges "${inputs[@]}" \
  --values "$out/values" --runtime "$out/runtime" --lean-bin "$leanbin" --out "$out/ranges"
python3.12 -OBS "$d/operand_proofs.py" --run-execution --out "$out/execution" --lean-bin "$leanbin" \
  --inner "$inner" --values "$out/values" --jobs 4
python3.12 -OBS "$d/operand_proofs.py" --run-lookup --out "$out/lookup" --lean-bin "$leanbin" \
  --inner "$inner" --values "$out/values" --execution "$out/execution" --jobs 4
```

The family guides above give their native build requirements.
For the [memory-loop driver](effect-mops.md), `object` is the repaired
Arm object and `gmp` is the LP64 GMP prefix.

```bash
python3.12 -OBS "$d/integrated_build.py" --run-mops "${inputs[@]}" \
  --values "$out/values" --object "$object" --gmp "$gmp" --lean-bin "$leanbin" --out "$out/mops"
```

For a [matching local checkout](packets/README.md),
`python3.12 -OBS formal/native/reconciliation/semantics_packet.py --stage effects "$review" --jobs 2`
reconstructs the inputs from the sealed packet, rechecks pinned
reports and regenerates the inventory. It runs no archived executable.
Use fresh qualification for Lean, `leanchecker` and native replay.
