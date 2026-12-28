# Proving the full private counter inventory

The [borrower reader](LoanCallerBorrowReader.lean) extends the
[scalar counter reader](LOAN-CALLER.md) to check the first 16
positions. Together the checks cover all 27 positions of the nested
release and all 29 of the grouped release.

## The general implication

[`Borrower.bytes`](LoanCallerBorrowSound.lean) assumes only that
`Borrower.read label x` returns a report. It identifies a unique
projected program and the corresponding authenticated table. It
preserves the caller and helper result, including the return value
and array writeback for every input byte and dispatch schedule.

The [declaration check](LoanCallerBorrowSource.lean) compares every
serialized field of functions 5 through 8 with the earlier combined
Core. This includes `put`, `fan`, `relay` and `dispatch`, their
annotations, local names, body operations, sites and source spans.
The separate graph check requires the corresponding borrower graph
at final destination index 1. A program with different source spans
can fail this test even when it has identical behavior.

The [printer](LoanCallerBorrowSyntax.lean) builds the statements from
the local names, types, checked lengths, index and window operations,
field updates and call writebacks of those four fixed declarations.
No inventory text is used as printer input. Lean elaborates that text
and checks that its ordered conjunction is exactly
`Sequence.Claims.Obligations 1`.

| Positions | Procedure | Checked claims |
| --- | --- | --- |
| 1–2 | `put` | Each nonempty slice admits index zero |
| 3–8 | `fan` | Endpoint order, lengths, intervening index and disjointness |
| 9–10 | `fan` | Both field slices satisfy the helper precondition |
| 11–13 | `relay` | Intermediate store, destination and read from the other field |
| 14–16 | `dispatch` | Both indices and their required inequality |

The reader selects the actual first 16 files and their decoded identity
records. It runs the prior original route for 14 positions and the
prepared field-slice route for positions 9 and 10. Both routes check
canonical evidence and invoke the existing arithmetic kernel model.
The theorem retains these replay equations for the supplied files.
`Sequence.Certificates.checked` derives the propositions from the
successful checks and the original hypotheses, including side conditions
for goals simplified to a single negative row.

The [ledger proof](LoanCallerBorrowLedger.lean) joins this prefix to
the derived caller and helper statements. Each position carries a
proof of its printed proposition, the statement identity and the
canonical evidence identity. The same 16 propositions establish
`Sequence.Covers` and `Sequence.Entire` for the projected borrower
graph. This applies `Makoto.S1.sound` in the sequence semantics,
including termination and the return guarantee for every admitted
start. `Borrower.full` also retains the earlier loop and receipt
conclusions.

## Applications and checks

[`Borrower.releases`](LoanCallerBorrow.lean) uses both actual streams.
It starts from the parsed trees with kernel-checked canonical encodings.
The [VM](LoanCallerBorrowVM.lean) separately runs the parser and full
reader on both byte streams. [`Borrower.alignment`](LoanCallerBorrowCompare.lean)
checks every generated borrower ID, text and elaborated proposition
against each earlier inventory. `Borrower.published` transports the new
proofs to the 56 published positions.

The earlier nested receipt package bundled facts about authentication
and the old proofs of the formulas. [The nested application](LoanCallerBorrowEarlier.lean)
uses the individual authentication equations and recombines the
successful weight checks. The concrete applications reuse previously
checked per-file replay equations. Neither application depends on
the previous proofs of the two borrower inventories.

Lean and `leanchecker` checked nine new modules. The assumption audit
covered 120 theorem declarations. The dependency walk required 47
declarations and excluded 35 for `Borrower.bytes`. The counts were
55 and 25 for `Borrower.releases` and 63 and 19 for
`Borrower.published`. Each walk requires both replay routes, the
borrower kernel, the sequence soundness theorem, caller arithmetic
and the control simulation.

On each release the VM rejected 16 altered statement texts and 16
canonical, decodable files with all weights set to zero. It also
rejected exchanged field-slice files and a swap between original
and prepared routes. The source gate rejected removing the helper
preconditions, moving a call site, renaming an argument and reversing
the dispatch statements. These 76 negative controls exercise the
individual checks after both complete streams pass.

The general implication remains limited to these borrower declarations
and the two supported counter layouts. It does not cover arbitrary
control trees, calls from `main`, the general Rust translator or
execution of the native binary. The printed statements rely on the Lean
parser and elaborator. Neither receipt is promoted beyond S0.

## Reproduction

Use Python 3.12 and Kamotsu from this checkout. Set `evidence` to the
directory containing the `caller` and `borrower` report directories.

```sh
root=target/services-02
prior="$root/qualification-retry-20261221"
check_borrower() {
  python3.12 -OBS formal/lean/audit/S1/loan_loops_receipt.py --stage borrower \
    --bundle "$root/qualification-sail-20261221/s1" \
    --dispatch "$root/qualification-dispatch-20261221/s1" \
    --loops "$prior/recognized-loops" --release "$prior/recognized-release" \
    --combined "$prior/recognized-combined" --step "$prior/recognized-step" \
    --caller "$evidence/caller" "$@"
}
check_borrower --archive "$evidence/borrower"
```

The archive check regenerates sources and compares the pinned report
without executing Lean. For incremental source replay use Lean and
`leanchecker` 4.30.0 on `PATH` and set `caller_tree` to the checked
[caller working tree](LOAN-CALLER.md). The measured run trusted
712 earlier objects after matching all regenerated parent sources.
Omit `--checked "$caller_tree"` to rebuild them.

```sh
ulimit -S -s 65520
work=$(mktemp -d)
check_borrower --work "$work/replayed" --checked "$caller_tree" --jobs 2
cmp "$work/replayed/report.json" "$evidence/borrower/report.json"
```
