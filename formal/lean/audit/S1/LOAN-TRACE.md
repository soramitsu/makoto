# Source-ordered dispatch and nested loan traces

[The nested interpreter](LOAN-INNER.md) can now run directly at each
dispatch in the decoded Core body. Both test programs use the same
interpreter and the same typed proof rule. The namespace is
`Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced`.

## General result

[The machine](LoanTrace.lean) reads the program's graph, call plans
and structured code. It executes a direct dispatch where that call is
written. A step call first suspends the counter, preserving the previous
byte in slot 5. It suspends the step caller for the dispatch, restores
the step frame, subtracts one and restores the counter. The final
write of the result then replaces slot 5. Each dispatch records the
actual held frames, initialized arguments, child reply, resumed frames
and all five nested calls. Newer records appear first.

[The call proofs](LoanTraceCalls.lean) cover arbitrary input rows, every
positive byte argument to step and every legal loan restoration order.
[The block theorem](LoanTraceBlock.lean) derives the transition from the
typed local obligations. A proof-only model `both` retains a successful
transition when its output frame agrees with the original interpreter.
The block proof establishes that agreement for every admitted operation.
The executable interpreter never calls this proof-only model.

[The transfer](LoanTraceDerive.lean) extends the original loop invariant
with a safe history. [The projection](LoanTraceProjection.lean) preserves
the fuel, cursor, returned value and full frame. [The stack proof](LoanTraceStack.lean)
shows that earlier histories are suffixes of the recorded list because
new records go at the front. [The theorem `safe`](LoanTraceSound.lean)
requires the decoded borrower and helper interface, the syntax-directed
`Structured.Valid` obligations and an admitted initial frame. Under these
hypotheses every legal schedule terminates with the specified result.
Every reachable stack state has a safe history, can complete to that
same result, and either has a next step or is the terminal state.
The statement includes arbitrary admitted sequences, branches, loops,
early returns and labelled jumps. It imposes no fixed counter shape.

## Two release instances

| Core body | Dispatches at zero | Dispatches for positive n | Local slots |
| --- | ---: | ---: | ---: |
| Count | 1 | n + 1 | 7 |
| Nested | 2 | 2n + 1 | 9 |

Each dispatch reaches five nested calls. Two of those calls transfer
whole exclusive roots. The endpoint formula for each release counts
both quantities and specifies the entire list of step and direct tags.
Step tags include argument, prior slot 5 and written predecessor.

* For [Count](LoanTraceCertified.lean), `certified` includes the original
  24-receipt binding and quantifies over every projection of those Core
  bytes. The final frame equals `Loop.answer` on every slot.
* For [Nested](LoanTraceSecond.lean), `nested` uses its own verified
  projection and typed obligations. It handles the initial dispatch, the
  inner break after an extra dispatch and a continue targeting the outer
  loop. This proof verifies the decoded Core directly. The 27 receipt
  files belong to the second release and are checked by the production
  replay. This theorem does not bind the second set of proof weights.

The general result requires the recognized service interface and the
supported scalar operations. Untyped inputs, arbitrary helper bodies,
general source lowering and equivalence to unrestricted Rust execution
remain open. The [schedule proof](LOAN-ORDER.md) establishes exact
agreement between different legal schedules.

## Measured checks

Lean and `leanchecker` verified 12 modules against 485 source-matched,
previously checked parent modules. The audit covered 148 theorem
declarations and checked dependency paths separately for each release.
The allowed logical principles are propositional extensionality,
quotient soundness and classical choice.

The [VM exercise](LoanTraceExercise.lean) parsed both Core files. For
each release it executed the 256 byte inputs and 255 positive step
inputs. Each step-only trial supplied a live result slot at entry.
It checked call placement, cursor, held roots, child replies, nested
layout, previous byte and written result. Across both programs it
executed 98,943 dispatches. Comparison with the Rust observations
matched all 1,022 procedure results and 28,616 output array bytes.
The Rust comparison covers the identifier, argument, input array,
result and output array. Internal log checks run in Lean.

Six invalid executions per program covered insufficient syntax depth
and execution fuel, malformed array, out-of-domain byte, zero step
argument and missing dispatch input. Nine changed comparison records
per program failed the byte checks.

## Reproduction

Use Lean and `leanchecker` 4.30.0 on `PATH`, Bash and Kamotsu
from this checkout. The [native generator](loan_cases/src/stages.mkt)
reads [the trace plan](loan_cases/trace.json) to write the assumption and
dependency checks. Set `packet` to the extracted
`qualification-sail-20261221` directory and `artifacts` to the
`s1` subdirectory of the dispatch qualification. The first invocation
checks the pinned report, re-creates the proof sources and compares
both saved VM outputs with the saved ones of the interpreter offline. The second invocation checks
the complete import closure and reruns the VMs.

```sh
s1=formal/lean/audit/S1
work=$(mktemp -d)
if [ "$(uname)" = Darwin ]; then ulimit -S -s 32768; fi
run_trace_audit() {
  bash "$s1/loan_trace.sh" --bundle "$packet/s1" \
    --combined "$artifacts/combined" --nested "$artifacts/nested" \
    --rebase "$artifacts/rebase/observed.json.gz" --weights "$artifacts/weights/observed.json.gz" \
    --trace "$artifacts/rust.json" --nested-trace "$artifacts/nested-rust.json" "$@"
}
run_trace_audit --archive "$artifacts/traced"
run_trace_audit --out "$work/traced"
cmp "$work/traced/report.json" "$artifacts/traced/report.json"
```

For the incremental mode used here, add `--trusted DIR` for each
verified parent tree to the second invocation. Cover the combined
certificate proof, inner interpreter and both structured control
instances. That mode regenerates and matches every parent source and
trusts the corresponding objects.
