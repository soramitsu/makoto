# Linking counter executions to issued statements

[The combined reader](LoanLoopsReceiptSites.lean) runs the
[loop checker](LOAN-LOOPS.md) and the
[receipt checker](LoanRecognizeRelease.lean) on a single stream.
It traverses the decoded counter body in source order, including both
arms of each conditional. It reads the statement sites for the outer
and inner loops, the helper call, addition, continues and return.
It also reads the helper's subtraction and return sites. The expected
borrower prefix contains the fixed 16 obligations of this family.

[The general theorem](LoanLoopsReceipt.lean) `Receipt.bytes` has one
premise, `Receipt.read label stream = some report`. It gives a unique
Core projection, a nonempty ledger, complete ordered coverage of that
ledger and the [execution theorem](LoanLoopsReceiptPaths.lean).
The Ofuda class and ID must match each expected row. That position in
the ledger, statement inventory and evidence sequence must agree on
identity. The decoded certificate must have canonical bytes and match
the released base, goal and evidence digest. The input label is the
chosen identity of the Ofuda.

For every input byte and pair of borrowed records, all choices of
dispatch schedule reach a common result with the specified writeback.
Every reached loop head has a position for its entry invariant. Outer
heads have positions for preservation and termination too. Every
rank from the input down to zero is reachable. At positive ranks the
helper precondition holds on the projected argument. The helper
subtraction stays in range. The exit has a counter postcondition
position. This theorem also holds for recognized inputs outside the
two examples. It makes no inference of arithmetic validity from a
digest or a certificate's shape.

## Applying the exact propositions

[The joint theorem](LoanLoopsReceiptPaired.lean) `Receipt.paired` has
no premises. It specializes to the two original releases, with their
own byte encodings, decoded programs, statement and evidence order,
certificates, and operational semantics.

| Counter | Core bytes | Ofuda bytes | Ordered statements | Scalar positions used by the live rules |
| --- | ---: | ---: | ---: | --- |
| Nested | 19,581 | 10,843 | 27 | 17–27 |
| Grouped choice | 20,200 | 11,462 | 29 | 17–22 and 25–29 |

Positions in the table above start at one. Lean list indices start at
zero. All 56 statements receive proofs. Positions 23 and 24 in the
second release describe a branch where two tests of the same unchanged
value disagree. The live rules for that release avoid those premises.

* [Source capture](LoanLoopsReceiptSyntax.lean) records the substring
  of each inventory expression elaborated by Lean as a proposition.
  Each generated claim contains its ID, that literal text and the
  proposition. The kernel checks equality of the entire ordered list
  of ID and text pairs with the statement input used in the receipt
  proof. The proof of the original conjunction supplies the proof at
  each index. The generator takes only the two pinned inventories.
* [Resolution](LoanLoopsReceiptResolved.lean) connects a reached head
  or returned state to one unique row containing the class, exact ID,
  statement, proved proposition and corresponding evidence.
* [The arithmetic proof](LoanLoopsReceiptRules.lean) takes its premises
  directly from the recorded positions above. It applies the existing
  path lemmas to typed borrowed arrays, including the arrays after
  calls, to derive the three scalar rules for entry, iteration and exit.
* [The return proof](LoanLoopsReceiptReturn.lean) applies those rules to
  the decoded code and layout checks. It establishes frame bounds,
  the declared counter postcondition and an ordinary execution path
  to the shared outcome for every schedule. The dependency audit for
  `exit27` and `exit29` excludes the independent scalar derivation
  `Infer.generate`, the prior all-schedule result and the previous
  execution theorem. Each proof requires its own recorded statements.
  The closed application also retains the independent loop argument.

This scope covers the recognized private counter family and fixed
borrower graph. For other inputs the general byte theorem checks row
identity, coverage and operational semantics. It does not regenerate
Ukehi formulas from arbitrary Core or prove arbitrary witnesses valid.
The Lean elaborator is trusted for reading the supplied propositions.
The theorem uses the existing Lean machine and release-specific
arithmetic proofs. Rust execution equivalence and general S1 soundness
remain open.

## Checks and reproduction

The [VM controls](LoanLoopsReceiptVM.lean) parse the original bytes and
check both released tables. Each release has seven class mutations
with recomputed Ofuda labels. The earlier receipt reader must still
accept them and the combined reader must refuse them. The VM separately
checks four edited IDs against the alignment predicate and a moved
loop site on the decoded program. The moved site must pass annotation
checking. [Kernel controls](LoanLoopsReceiptMismatch.lean) also prove
the moved site's incompatibility with the original earlier table.
The concrete kernel applications use canonical encoding and schema
decoding. The executable parser is exercised separately.

The measured incremental run reused 655 checked parent objects after
matching their sources. Lean and `leanchecker` checked 14 new modules,
including two generated inventory modules. The audit checked 137
theorem declarations. The dependency walk followed both statement
applications and the 13 new arithmetic checks in the grouped release.

| Conclusion | Required declarations | Excluded declarations |
| --- | ---: | ---: |
| General byte theorem | 28 | 56 |
| Earlier return from recorded positions | 11 | 13 |
| Grouped return from recorded positions | 11 | 13 |
| Joint release theorem | 76 | 4 |

The [Makoto emitter](loan_cases/src/claims.mkt) reads the 27- and
29-goal inventories in order and places the first sixteen statements of
each list in the borrower section. To compare these Lean files with the
original source digests using freshly generated inventories, run
`sh formal/lean/audit/S1/loan_cases/check.sh --rust`.

Use Python 3.12 and Kamotsu from this checkout. Set `prior` to the extracted
Sail qualification, `s` to the dispatch qualification's `s1` directory,
`evidence` to the directory containing the three new reports and
`work` to an existing scratch directory.

```sh
x=formal/lean/audit/S1
run_loop_receipts() {
  python3.12 -OBS "$x/loan_loops_receipt.py" \
    --bundle "$prior/s1" --dispatch "$s" \
    --loops "$evidence/recognized-loops" --release "$evidence/recognized-release" "$@"
}
run_loop_receipts --archive "$evidence/recognized-combined"
```

The comparison regenerates all sources and checks the pinned reports
without running Lean. With Lean and `leanchecker` 4.30.0 on `PATH`,
use a new directory for a full replay. On macOS the measured shell
stack limit was 65,520 KiB.

```sh
run_loop_receipts --work "$work/combined" --jobs 2
cmp "$work/combined/report.json" "$evidence/recognized-combined/report.json"
```

For incremental replay add `--checked "$work/loops" --checked "$work/release"`
to the first command of the last block. These directories must contain
the prior objects and their matching regenerated source files.
