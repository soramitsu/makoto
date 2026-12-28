# Writeback order throughout a structured execution

This proof strengthens [the traced interpreter](LOAN-TRACE.md). It
works in `Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced.Order`.

For each program that meets `Structured.Interface` and has a proof of
`Structured.Valid` for the decoded body and input, [`checked`](LoanOrderUniform.lean)
produces a single return value, full state and cursor **before** the
schedule is chosen. Its `Uniform` result covers every permitted
schedule. A choice can vary by structured block, borrower function and
call site. Each choice permutes the admitted list of replies.

* [Call replay](LoanOrder.lean) uses the initialized entry in a
  completed record and the nested interpreter's proof for every
  restoration order. It preserves the actual held frames, callee
  arguments, replies, restored frames and all inner events.
* [Path replay](LoanOrderStack.lean) switches the schedule at every
  step. Every prefix of a successful run carries an earlier history
  of the same terminal state. Every reachable configuration under
  one schedule is reachable under any other schedule.
* [Budget preservation](LoanOrderFuel.lean) replays the evaluator
  at the exact same recursion and loop budget. In the sequence and
  loop cases it uses the continuation machine to recover safety of
  an intermediate history from safety of the endpoint.
* [Uniform execution](LoanOrderUniform.lean) uses terminal uniqueness
  to prove equality for **all** fuel values, including a failed
  evaluation with insufficient fuel. Equality includes the full log,
  every slot, result and cursor. It also gives both directions of
  stack reachability and completion under each schedule.
* [The two release proofs](LoanOrderReleased.lean) combine this result
  with the respective exact call histories. Count retains the original
  24-receipt binding. Nested uses its own projected Core and typed
  obligations. Both cover every byte and every input array in the
  checked row representation.

The theorem concerns the order of writing valid replies to the
caller. Program statement order remains fixed. It assumes the same
linked services, typed obligations and input discipline as the source
trace proof. It makes no concurrency or unrestricted ownership claim.

## Replay

Lean and `leanchecker` checked five additional modules against 497
source-matched previously checked modules. The audit covered 29 theorem
declarations. It checked the dependency path from each release and the
general theorem to the call, transition, path, fuel and uniqueness
proofs. The existing differential and refusal checks run under
[the trace replay](LOAN-TRACE.md).

Use Lean and `leanchecker` 4.30.0 on `PATH`, Python 3.12 and Kamotsu
from this checkout.
Set `packet` and `artifacts` as in the trace replay. From the
repository root, run the offline check followed by the fresh build.

```sh
s1=formal/lean/audit/S1
work=$(mktemp -d)
if [ "$(uname)" = Darwin ]; then ulimit -S -s 32768; fi
run_order_audit() {
  python3.12 -OB "$s1/loan_trace.py" --stage order --bundle "$packet/s1" \
    --combined "$artifacts/combined" --nested "$artifacts/nested" \
    --rebase "$artifacts/rebase/observed.json.gz" --weights "$artifacts/weights/observed.json.gz" "$@"
}
run_order_audit --archive "$artifacts/ordered"
run_order_audit --out "$work/ordered"
cmp "$work/ordered/report.json" "$artifacts/ordered/report.json"
```

For the incremental mode used here, supply `--trusted DIR` to the
second invocation for each verified source and object tree covering
the trace proof and its imports. The incremental mode matches each
regenerated source and trusts the corresponding object.
