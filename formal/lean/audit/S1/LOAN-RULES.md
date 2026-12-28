# Inferring counter rules from procedure contracts

The [grouped counter family](LOAN-CANONICAL.md) previously required
the caller of its general theorem to supply three scalar rules.
[The new proof](LoanCanonicalRules.lean) derives them for every accepted
composition from a decoded program and its checked service interface.
This gives an independent operational argument alongside the original
release inventory proofs. All prior evidence stays unchanged.

## What the test and proof establish

[The Boolean test](LoanCanonicalInfer.lean) takes a decoded program,
a candidate fragment, a syntax budget and a number of Boolean temporaries.
It checks the layout at procedure 9, sufficient space for the fragment
and exact equality with the grouped body read from Core. It reads the
procedure clauses and requires an empty precondition and the single
ensures clause that the result equals argument 0. At procedure 10 it
requires the positive input condition and predecessor result. Both
procedures must have empty declared effects, no divergence flag, no
intrinsic, no trait contract and no function rank. The helper must
have no loop annotations in its extracted specification.

The additional premise `Interface p` identifies the borrowed call graph,
helper body and three call plans via the existing graph and services
readers. It is separate from the Boolean test. In particular a matching
step specification alone cannot establish the actual invocation.

* At entry, an input byte, the same remaining count and zero accumulated
  units satisfy the inferred header.
* For a positive remaining count, `effect` uses the helper execution
  theorem to obtain the real writeback in slot 1 and extracts the
  predecessor equation by evaluating the declared postcondition on the
  returned value in slot 5. For every legal order, `advance` proves that
  this byte is strictly smaller, that the next total fits its word and
  that their sum remains the original input. The arithmetic rule in
  `generate` projects this universal result at one particular legal
  order. The execution theorem then handles every legal schedule.
* At exit, a nonnegative byte failing the positive guard must be zero.
  The total equals the original argument. The strengthened conclusion
  evaluates the actual decoded counter clauses on the initial arguments
  and the returned scalar.

`all_schedules` returns the complete frame, schedule and outcome theorem
for every byte and admitted array input. `from_bytes` transports it to
any projection of the same Core bytes under the specified decoder.
[The applications](LoanCanonicalRulesApplied.lean) discharge both the
test and the interface for every synthetic fragment and both production
nested counters. The test takes a proposed fragment. It does not discover
fragments, validate arbitrary source loop annotations or check Ukehi
receipts. The result concerns this private procedure family and its
Lean execution model. General S1 remains open.

## Checks and reproduction

The measured incremental replay trusted 576 earlier objects after
matching their regenerated sources. Lean and `leanchecker` 4.30.0 checked
three additional modules, with 220 theorem declarations audited. A
transitive dependency walk on the newer production result found all
15 required declarations including the helper postcondition proof.
It excluded nine alternatives including the earlier inventory argument,
the synthetic witness, the earlier nested execution proof and the
separate scalar arithmetic result.

[The VM controls](LoanCanonicalRulesVM.lean) read both production Core
files and accepted the expected procedures. Each file yielded eleven
refusals covering changes to clauses, effects, divergence, body, syntax
fuel, available slots and expected tree. Seven synthetic tests passed,
including a sequence of 64 dispatches. These controls check the Boolean
test separately from the interface proofs.

Use Kamotsu built from this checkout and the same `prior`, `s` and `work` variables as in
[the counter replay](LOAN-CANONICAL.md). From the repository root,
compare the saved report and reconstructed inputs without running Lean.

```sh
x=formal/lean/audit/S1
run_counter_rules() {
  python3.12 -OBS "$x/loan_recognize.py" --rules --bundle "$prior/s1" --dispatch "$s" "$@"
}
run_counter_rules --archive "$s/canonical-rules"
```

With the Lean tools on `PATH`, recompile and compare the result.
For the measured incremental mode add `--checked "$work/frame-check"`
to the first command after rechecking the frame corollary.

```sh
run_counter_rules --work "$work/rules" --jobs 2
cmp "$work/rules/report.json" "$s/canonical-rules/report.json"
```
