# Call summaries without a child interpreter

[LoanSummaryRules](LoanSummaryRules.lean) replaces the child prediction
premise used by the [length audit](LOAN-LENGTHS.md) with a condition on
every permitted return. It applies to arbitrary sequence graphs with
local instruction segments, ranked calls and continuations. The namespace
is `Makoto.S1.Loans.Nested.Borrow.Summary`.

## Proof rule

A summary is a relation on the actual arguments and returned frame,
indexed by procedure and signature. `obligations` checks the local segment,
looks up the child, checks its arguments, borrowing and rank, then requires
the continuation to work for **every** child output satisfying the
summary and `Return` relation. It never consults a child body to decide
the continuation. The independent `Calls.Certified` check from the length
audit still supplies the static tickets. Nonnominated local operations
still go through their normal checks.

`Closed` requires a proof for every procedure and every legal entry.
`respects` inducts over finite derivations. The child induction proves
its own summary before that fact is used by the caller. A separate
induction proves uniqueness directly from local steps and write-back.
[LoanSummarySound](LoanSummarySound.lean) uses those results to prove
the original sequence program's weakest preconditions and total
correctness. Its `Guarantee` provides the summary, termination, a safe
S1 run, the unique final frame and the safety condition for every run.
A contradictory summary cannot be used to make an implication about
callers vacuous, because the independent totality argument would
then produce a return satisfying that contradiction.

## Checked releases

The new proofs cover the borrower component of the combined release
and each earlier final-index release from zero through five.
[LoanSummaryCheck](LoanSummaryCheck.lean) checks placement of the
seven bounds and congruence tickets against actual decoded procedure
names, versioned slots, field names, positions and sizes.
The six generated modules repeat the static check from each original
Core and its own inventory and receipts. [LoanSummaryRelease](LoanSummaryRelease.lean)
uses the existing combined projection, where the scalar functions are
excluded and the empty main is renumbered. Each module includes the
complete sixteen-position issuance proof from its parent and ties each
of the seven tickets to the corresponding identity and evidence file.
`Closed` and `Certified` are both discharged.

[LoanSummaryValues](LoanSummaryValues.lean) defines the contracts over
values. [LoanSummaryPut](LoanSummaryPut.lean) proves put changes just the
first byte of its mutable slice and installs the two scalar outputs.
Only the exclusive formals influence restoration. The lengths of
the two positive slices can vary independently. As in the parent
proof, the local dynamic argument covers mathematically longer lists
than the source's 64-bit length domain. The real fan calls use length
two. [LoanSummaryRelay](LoanSummaryRelay.lean) proves the caller
properties across both fan calls and the intermediate writes. It
separately proves the shared argument is retained.

For arbitrary rows x, y, u and v, dispatch starts with the pair of
pairs (x,y), (u,v). The first pair is preserved. In the second pair,
the left row starts from u, gains y's flag in byte 0, eight in byte 2
and nine in the flag. The right row starts from v, gains y's flag in
byte 0 and nine in the flag, then receives eight in byte k. When k
is zero, the final store overwrites that first change.
`Summary.output` proves this for all six original indices.
`Summary.combinedOutput` proves it at index one in the combined release.
The converse in [LoanSummaryFamily](LoanSummaryFamily.lean) excludes
any larger natural index using the original quantified write claim.

## Independence and controls

The dependency audit visits the types and proof bodies of all constants
in the core extension, including all six generated modules, and follows
their dependencies transitively. It rejects references to the old
sequence interpreter, walker, return predictor, prediction lemma,
coverage and interpreter result interfaces, or the former dynamic
residual proof. It also requires detection of the predictor in the old
`Lengths.Merged.total` proof. The recorded run reached 15,026 declarations. The exact twelve exclusions and the
generated audit are recorded by the driver.
[LoanSummaryInterface](LoanSummaryInterface.lean) is deliberately outside
this dependency test. It derives the familiar `Sequence.Entire` comparison
as a corollary after obtaining the independent guarantees, and exposes
the previous `Bound16` authentication proof. It is included in the
ordinary kernel, leanchecker and assumption audits.

[LoanSummaryControls](LoanSummaryControls.lean) proves five refusals.
They cover a stale index position, nondecreasing call rank, a false
output, an empty child contract and a relay contract that is too weak.
For the last control, an identity reply is well typed and restorable.
It would satisfy the weakened contract but leave an observed cell
at zero when the caller requires eight. No child execution is used to
manufacture that counterexample.

## Replay

Use the same ownership `prior` and `artifacts` directories as the
length audit, now also including `summaries/report.json`. The
[Makoto reader](loan_cases/src/summary.mkt) checks the six Core digests
and 42 selected receipts, finds each unique length premise and emits the
six execution modules. The [shared auditor](loan_cases/src/stages.mkt)
generates the assumption and term checks and validates both replay logs.
Use a Kamotsu built from this checkout to compile the reader, or set
`S1_LOAN_DRIVER` to the absolute path of a matching `s1_loan_cases` binary.

```sh
audit=formal/lean/audit/S1/loan_lengths.py
python3.12 -OBS "$audit" --summaries --bundle "$prior" --artifacts "$artifacts" \
  --check-report "$artifacts/summaries/report.json"
```

This reproduces the sources and pinned report without executing Lean.
For a clean single-worker replay, put Lean 4.30.0 and
leanchecker on the search path.

```sh
work="$(mktemp -d)"
nice -n 14 python3.12 -OBS "$audit" --summaries --bundle "$prior" --artifacts "$artifacts" \
  --report "$work/report.json" --emit "$work/sources"
cmp "$work/report.json" "$artifacts/summaries/report.json"
```

The recorded run used `--checked-dependencies DIR` for the 302 previously
checked parent sources. This repeatable option checks the sources and
trusts their compiled objects. The new 16 modules run through Lean and
leanchecker. The assumption audit checked 349 theorem declarations and permits `propext`, `Classical.choice`
and `Quot.sound`.

The method still requires proving `Closed` for the proposed summaries.
These examples use summaries designed for the four released procedures.
The generic result is for the existing typed local and loan semantics.
The source observer, raw inventory association and wider S0 compiler
boundary described in the parent packets remain. The result does not
establish general source lowering, the mixed scalar caller or native
machine-code correctness.
