# From mixed scalar receipts to nested call traces

[FullTrace.whole](CoreVCMixedStructuredTrace.lean) takes a successful
[structured release check](CoreVCStructuredReceipt.lean) with a
qualified arithmetic kernel. It produces a Core projection. In every
such projection, the entry has a unique terminal frame and a unique
ordered trace of **all** procedure invocations. Each event contains the
target index, actual argument values, terminal callee frame and returned
integer. For every event the actual preconditions, result typing,
postconditions and parameter preservation hold. [FullTrace.procedure](CoreVCMixedCoverage.lean)
gives the corresponding result for every ordinary procedure on every
admitted input. This includes functions that `main` never calls.

## Semantics and proof

[Eval](CoreVCMixedTrace.lean) is an inductive big-step semantics with
separate rules for empty blocks, sequencing, writes, checks, branches,
calls and the two loop outcomes. A call reads the arguments in its
caller, resolves a procedure in the same program, evaluates its body
in a new frame, checks the type of the destination and writes back the
returned value. The event precedes its nested events. Both the loop
test and body can make calls. A final false test still contributes
the events from its head. The relation contains no fuel or contract
tests. Two derivations on the same block and starting frame must agree
on both final state and trace.

The [executable semantics](CoreVCMixed.lean) has two interpreters.
One checks all procedure admissions, including the argument slots and
the private target index. The other omits this monitor. A successful
run persists at greater bounds in both interpreters, and admission
monitoring can be erased. The [coverage proof](CoreVCMixedCoverage.lean)
constructs a finite derivation from the monitored run and uses the
procedure theorem on every invocation. Determinism gives the contract
conclusion for **any** derivation. Existence comes from generation and
proof checking. No successful evaluation is an input to the theorem.

The [generator](CoreVCMixedTable.lean) uses the original order of the
function table. Interprocedural calls either decrease the procedure
rank or make a direct recursive call with a decreasing parameter tuple.
The [loop proof](CoreVCMixedCycle.lean) establishes termination from
its own decreasing tuple. The [write footprint](CoreVCMixedCut.lean)
includes destinations of calls and writes in every nested head, body
and branch. At a loop cut only unmodified live values can be retained.
The scope proof keeps earlier symbolic names available across inner
cuts. This permits a loop inside a branch and a call inside a loop,
including nested combinations.

The executable readers use syntax depth 32 and a bounded proof
scheduler. The scheduler allows 1,024 transitions for a goal with
more than two weight lists. Exceeding a bound gives no successful
check. Termination of admitted procedures has no fixed stack or
iteration budget.

## Every execution prefix

[Machine.step](CoreVCMixedMachine.lean) executes a single control-stack
operation. It decodes a statement, executes a basic instruction, handles
a loop test, enters a fresh frame or restores a caller. The transition
function has no contract checks. It emits a label for entry to a callee
and another when the callee returns to the stored frame.

`Machine.resume` uses a big-step derivation and the contract proof for
every invocation to build a finite sequence of transitions, with an
arbitrary safe continuation. The proof
handles the last false loop test and the return of a nested call before
the caller resumes. `Machine.progress` shows that every reachable
prefix either ends in the designated terminal frame or admits a next
step. The function determines that step uniquely. At each push the
actual arguments meet the callee precondition. A pop satisfies the
return contract for the saved arguments. The prefix relation assumes
none of these properties. `Machine.bounded` excludes an infinite run.

`Machine.release` accepts either entry verifier below and establishes
this result for the main body before its checked unit return.
`Machine.procedure` gives the same result for the body of each
admitted call through its final frame. `Calls.Answer` separately
proves evaluation and typing of the result expression. This theorem concerns
the projected scalar language. It leaves resource limits on a physical
stack and the production runtime open.

## Which entry is checked

* [Mixed.total](CoreVCMixedReceipt.lean) covers private procedures.
  It establishes no entry-point property.
* [MixedEntry.total](CoreVCMixedEntryReceipt.lean) additionally checks
  `main::main`, its command list, typed copies and calls to procedures
  with no preconditions. It regenerates private goals on a table with
  the unit entry blanked. Both the release digest and execution use
  the original program. [FullTrace.release](CoreVCMixedCoverage.lean)
  adds the full call trace.
* [Structured.Replay.total](CoreVCStructuredReceipt.lean) also regenerates
  the entry's own obligations at its actual table position. It covers
  conditionals, arithmetic, loops and calls with preconditions in the
  entry. [FullTrace.whole](CoreVCMixedStructuredTrace.lean) retains the
  immediate entry trace as well as the complete trace.

## Release checks

The three releases below use `MixedEntry.check`. In each, `main` calls
`count(9)` and `count(255)` and copies the results. The caller's four
slots are `[9, 9, 255, 255]`. A private helper `step` requires a positive
argument and returns its predecessor. The relation `total + left = n`
connects a `u16` accumulator to the original `u8` input.

| Case | Loop structure | Core bytes | Ofuda bytes | Goals | Witness bytes | Matrices | Rows |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Count | Call in the body | 8,149 | 5,256 | 8 | 2,605 | 13 | 237 |
| Guarded | Branch around the loop | 8,673 | 5,259 | 8 | 2,740 | 15 | 302 |
| Nested | Additional inner countdown with a call | 9,664 | 6,484 | 12 | 3,920 | 17 | 359 |

[The replay driver](corevc_mixed.sh) reads the actual Core, Ofuda,
Prelude and evidence files. Observer traces suggest decompositions.
The proof rechecks the syntax, ordered statements, identities, branch
matrices, arithmetic and proof plans against the bytes. It proves that
`count(x) = x` for all 256 values. [The caller proof](CoreVCMixedCaller.lean)
specializes this result to the two invocations and uses the monitored
execution to derive the full subcall contracts.

Three negative programs have an empty entry and use the same private
generator. Requiring `x > 1` instead of `x > 0` fails at
`main::count#s4.precondition.1` and `main::count#s6.precondition.1`
in Strict and GuardedStrict. Replacing the inner decrement by a copy
in NestedStall fails at `main::count#s5.termination.1`. For each change
a kernel-checked valuation refutes the original obligation. Correctly
regenerating this inventory alone does not imply validity.
[The interpreter controls](CoreVCMixedExercise.lean) check both file
orders and eight modified releases per positive case. The replay driver
checks the exercise source and all three assumption-audit script hashes
for both saved and fresh reports. The saved mode checks the recorded
results without executing Lean. They also check
the small-step result and match target and argument values on every
return against an independent stack. The test limit of one million
steps is confined to this executable exercise.

| Case | Transitions | Matched calls | Peak nested calls |
| --- | ---: | ---: | ---: |
| Count | 4,785 | 266 | 2 |
| Guarded | 4,795 | 266 | 2 |
| Nested | 10,593 | 530 | 2 |

The cold run checked 319 modules with Lean and `leanchecker`. The
assumption audit inspected 876 declarations for Count, 876 for Guarded
and 1,048 for Nested. These numbers overlap. Only `propext`, `Quot.sound`
and `Classical.choice` are admitted. A second replay reusing matched
prerequisites produced the identical report. Its SHA-256 is
`ae2300fd357813b025af7c3f64995a92a80b65512c7ac863297b704a3bf43a86`.

To limit peak memory, manifest parsing, encoding, statement hashes
and the Core hash have their own modules. Earlier attempts with a single
module exhausted the main thread stack or the memory limit. The
macOS command below raises the subshell stack limit for Lean.

## Reproduce

Use Lean 4.30.0 with `leanchecker` and set `KAMOTSU` to a compiler
built from this checkout for the Makoto audit tools. Set `packet` to
the extracted `qualification-sail-20261221`. Run from the repository root.

```sh
s1=formal/lean/audit/S1
mixed="$packet/s1/mixed"
work=$(mktemp -d)
(
if [ "$(uname)" = Darwin ]; then ulimit -S -s 32768; fi
bash "$s1/corevc_mixed.sh" --bundle "$mixed" \
  --jobs 4 --report "$work/report.json"
)
cmp "$work/report.json" "$mixed/report.json"
```

For a saved-report comparison without Lean, run

```sh
bash "$s1/corevc_mixed.sh" --bundle "$mixed" \
  --check-report "$mixed/report.json"
```

`fixtures/README.md` in the packet describes the original empty-entry
controls. The optional `produce_entry.py` takes a fixture directory,
a fresh destination, the immutable native compiler and the Core
observer. It rebuilds a positive case with its nonempty caller and
compares every private goal and certificate with the original. The
archived traces still refer to these identical private obligations.

## Boundary

These are S0 audits of a specific scalar Core fragment. The handwritten
decoder, generator and evaluator have no general equivalence theorem
with production Core or Rust Ukehi. The proof does not include reference
arguments, non-Copy resources, arbitrary mutual recursion, exceptional
unwinding, host effects or concurrent execution. The
[nested loan results](nested_loan/BORROW-CERTIFICATES.md) use a separate
semantics. S1 requires a common production theorem across those features.
