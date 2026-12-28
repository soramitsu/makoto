# The executable entry of the two counter releases

Both programs end with `fn main() {}`. Their actual entry is Core
function 11. It takes no arguments, has no locals, preconditions,
postconditions or effects, and immediately returns unit. Neither entry
calls `count`. The [counter result](LOAN-CALLER-BORROW.md) describes a
separate invocation of the private procedure at index 9 in the full
Core program.

| Release | Function span | Unit return span | Statement site |
| --- | --- | --- | --- |
| Nested | 1429–1441 | 1440–1441 | 0 |
| Grouped choice | 1577–1589 | 1588–1589 | 0 |

These are the recorded low and high source offsets in file 0. The
[concrete applications](LoanCallerMain.lean) identify the complete
declaration at each pair of spans.

## Result from an accepted stream

[`Main.bytes`](LoanCallerMainReader.lean) retains the complete borrower
and scalar proof when the extended reader succeeds. For every projection
of the accepted Core bytes it also establishes the following facts.

* The [entry recognizer](LoanCallerMainBody.lean) requires 12 functions
  and entry 11. It matches every field of the declaration, including the
  private name `main::main`, the empty argument and local lists, the
  unit type, and the one `Return none` at site zero. The locations are
  recovered from the program.
* The Core entry scanner sees precisely `[finish]`. Starting at the empty
  state, the direct entry relation finishes in that state with an empty
  event list. Both mixed entry runners agree. Every successful execution
  has that result and every successful trace is empty.
* The [borrower projection](LoanCallerMainSequence.lean) removes the
  counter and helper, so the original entry becomes index 9 of the
  smaller graph. Its body is the empty command list. The sequence
  soundness theorem gives termination and a unit return at the empty
  frame. The simulation leaves the frame unchanged for every order and
  every positive amount of fuel. Every final frame equals the starting
  frame.

The proof applies to empty entries matching this declaration on
programs accepted by the earlier reader. It does not extend the
entry theorem to arbitrary call bodies or establish equivalence to
Rust or native machine execution. Both releases remain at S0.

Lean and `leanchecker` checked four new modules. The assumption audit
covered 31 theorem declarations. The dependency walk required 29
declarations and excluded 13 for `Main.bytes`, with 34 required and
seven excluded for `Main.applications`.

The [VM](LoanCallerMainVM.lean) separately parses both original
streams, executes the entry event collector and checks seven changes
per release. They rename the function, insert a call to `count`,
change the return site, return a value, add an effect, remove the body
or point the entry directly at function 9. All must fail the entry
recognizer.

## Reproduction

Use Python 3.12 and Kamotsu from this checkout. Set `evidence` to the
directory containing the `caller`, `borrower` and `main` reports.

```sh
root=target/services-02
prior="$root/qualification-retry-20261221"
check_main() {
  python3.12 -OBS formal/lean/audit/S1/loan_loops_receipt.py --stage main \
    --bundle "$root/qualification-sail-20261221/s1" \
    --dispatch "$root/qualification-dispatch-20261221/s1" \
    --loops "$prior/recognized-loops" --release "$prior/recognized-release" \
    --combined "$prior/recognized-combined" --step "$prior/recognized-step" \
    --caller "$evidence/caller" --borrower "$evidence/borrower" "$@"
}
check_main --archive "$evidence/main"
```

The archive comparison runs without Lean. Use Lean and `leanchecker`
4.30.0 on `PATH` and set `borrower_tree` to the earlier
[borrower working tree](LOAN-CALLER-BORROW.md) for incremental proof
replay. This trusts the 721 previous objects after matching their
regenerated sources. Omit `--checked "$borrower_tree"` for a full
rebuild.

```sh
ulimit -S -s 65520
work=$(mktemp -d)
check_main --work "$work/replayed" --checked "$borrower_tree" --jobs 2
cmp "$work/replayed/report.json" "$evidence/main/report.json"
```
