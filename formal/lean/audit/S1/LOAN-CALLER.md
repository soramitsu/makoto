# Deriving the scalar obligations of a private counter

The [caller reader](LoanCallerReader.lean) extends the
[step reader](LOAN-STEP.md) to recognize both checked `count` bodies.
It keeps the existing loop checks, receipt authentication and helper
proof. It additionally validates the caller's declaration origins, sites,
operations and control flow against the [two supported layouts](LoanCallerSource.lean).
A final return site may vary above the last dispatch. The [statement
printer](LoanCallerSyntax.lean) builds the ordered binders, quantified
array constraints, frame equalities, branch guards and conclusions
for the selected layout. It reads no expressions from a release.

## What follows from success

[`Caller.bytes`](LoanCallerBytes.lean) assumes `Caller.read label x =
some report`. This gives an authenticated table with a unique projected
Core program. [`Caller.suffix`](LoanCaller.lean) covers every ledger
position after the 16 borrower goals. Each position has a generated
statement, proof of its elaborated formula, canonical decoded
certificate, goal and evidence identities and a successful arithmetic
check on that certificate's weights. The reader requires direct,
unprepared `makoto-linear/4` evidence without cuts, components or
steps.

The [soundness proof](LoanCallerSound.lean) uses the authenticated
weights to refute the matrices. For each nontrivial branch a failure
of the corresponding source formula would give an assignment satisfying
its signed inequalities. This connects the refutation to the original
binders and hypotheses. The [Makoto matrix generator](loan_cases/src/rows.mkt)
builds every row in order without reading a witness or an observed
matrix. Lean checks the proofs it generates. Several rules normalize
to a single constant contradiction. The reader checks that row and
its weight too. For these formulas the proof uses the original guard,
repeated premise, or two inconsistent tests of the same unchanged value.
No proof infers a source proposition from a digest or a constant
contradiction alone.

The caller and helper propositions supply the premises of the existing
counter semantics. For every input byte and typed array of two pairs,
every allowed dispatch schedule returns the count as a 16-bit value,
leaves zero in the remaining count and writes back the specified array.
The grouped layout has two additional positions for an unreachable
continue. Both receive proofs. Neither is needed to execute a live
iteration.

## Coverage

All positions below start at one. The counts include repeated formulas
at different positions. There are 17 distinct caller rules.

| Layout | Caller positions | Branches | Signed rows | Integer cells | Additional helper positions |
| --- | --- | ---: | ---: | ---: | --- |
| Nested | 17–25 | 13 | 402 | 6,922 | 26–27 |
| Grouped choice | 17–27 | 16 | 547 | 10,503 | 28–29 |

[`Caller.releases`](LoanCaller.lean) checks both applications. The
kernel compares all caller matrices and prepared inputs with the earlier
observations. The concrete proofs reuse the earlier equations for
decoding the original files and running the wire verifier, then prove
the corresponding statements from those results. The general theorem
takes arbitrary admitted weights. [`Caller.alignment`](LoanCaller.lean)
separately compares the ID, full text and elaborated proposition of
all 24 generated scalar positions with the previously captured claims.
`Caller.published` uses that equality to transport the new proofs back
to both inventories.

The kernel applications start at the parsed document and tree, with
proofs tying them to the canonical bytes. The [VM controls](LoanCallerVM.lean)
also parse the original byte streams. They reject 64 changed statements,
40 changed evidence inputs and six decoded Core edits. These include
exchanging join and rank premises across releases at the same ID,
zeroing all weights in a decodable file, exchanging evidence between
different matrix shapes, moving a dispatch, renaming a source variable
and changing the increment. The local origin check also accepts a later
return site.

Lean and `leanchecker` checked 35 new modules. The assumption audit
covered 599 theorem declarations. The dependency walk checked 53
required declarations and 107 exclusions for `Caller.bytes`. The
corresponding counts are 55 and 107 for `Caller.suffix`, 121 and 37
for `Caller.releases`, and 127 and 34 for `Caller.published`. Only
the last proof depends on the two previously captured scalar lists.

The earlier [combined receipt result](LOAN-LOOPS-RECEIPT.md) covers
ledger order and identities for the first 16 positions. The [borrower
extension](LOAN-CALLER-BORROW.md) adds their arithmetic checks and
source proofs for a fixed set of four declarations. This proof covers
two counter layouts. Other programs, Rust goal translation, the
production interpreter and execution of the native binary remain outside
the theorem. Lean's parser and elaborator are trusted for interpreting
the printed syntax.

## Reproduction

Use Kamotsu from this checkout. The focused check uses `jq` and `shasum`.
It compares the 29 generated caller modules with the original emitter’s
output, recounts branches, rows and integer cells for both layouts, and
checks the assumption audits and the dependency walks for all four
receipt stages. It also exercises malformed rules and reports. These
checks need no receipt packet or Lean installation.

```sh
sh formal/lean/audit/S1/loan_cases/check.sh
```

The shared Python 3.12 host regenerates the proof sources with Makoto
and checks the pinned archive without running Lean. Set `caller` to
the directory containing this report.

```sh
root=target/services-02
sail="$root/qualification-sail-20261221"
dispatch="$root/qualification-dispatch-20261221"
prior="$root/qualification-retry-20261221"
check_caller() {
  python3.12 -OBS formal/lean/audit/S1/loan_loops_receipt.py --stage caller \
    --bundle "$sail/s1" --dispatch "$dispatch/s1" \
    --loops "$prior/recognized-loops" --release "$prior/recognized-release" \
    --combined "$prior/recognized-combined" --step "$prior/recognized-step" "$@"
}
check_caller --archive "$caller"
```

Use Lean and `leanchecker` 4.30.0 on `PATH` for source replay. The
measured incremental run trusted 677 previously checked objects only
after matching every regenerated parent source. Use the directory
from a previous [step replay](LOAN-STEP.md) as `step`. Omit `--checked
"$step"` for a full rebuild.

```sh
ulimit -S -s 65520
work=$(mktemp -d)
check_caller --work "$work/replayed" --jobs 2 --checked "$step"
cmp "$work/replayed/report.json" "$caller/report.json"
```
