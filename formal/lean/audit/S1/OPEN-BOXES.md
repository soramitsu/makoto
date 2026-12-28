# S1 soundness for whole boxed words

[OpenBoxes.sound](OpenBoxes.lean) takes acceptance by the formal package
checker. For every Core projection of the checked bytes, it gives an
ordered receipt ledger and [Verified](OpenBoxesVerified.lean) for the
decoded linear procedures. There is no premise of a valid inventory,
a pre-supplied owner trace, an expected call count or a particular
fixture. The family theorem includes the preceding [loan](OPEN-LOANS.md)
and [scalar](OPEN-CORE.md) results under their own interpretations.
The caller selects the interpretation before checking.

## From bytes to synchronized execution

* [The package check](OpenBoxesLedger.lean) parses Core and Ofuda,
  checks canonical reconstruction and the supported metadata, and
  regenerates the goals from the erased word table. It uses the same
  named-file association, statement and evidence identities, and
  [arithmetic replay](OpenLoansEvidence.lean) as the loan checker.
  Identity alone cannot establish a goal. The formal kernel model has
  four required function lookups. The examples use the pinned model.
* [Linear.interpret](LinearDecode.lean) produces both payload commands
  and ownership plans from the same typed Core statements. It checks
  the ownership plan on both sides of every branch, including paths
  the scalar guards might make unreachable. [Shape](OpenBoxesShape.lean)
  further checks agreement of the plans with the translated S1 control
  structure and bounds the initial owners by the routine arity.
  An admitted procedure starts with all its boxed arguments present,
  containing exactly the corresponding input words.
* [Joint](OpenBoxesJoint.lean) is a single derivation of a payload
  execution and owner walk. It chooses the same branch and executes
  the same rounds, jumps and exits. A completed call passes the
  return value of that actual child run to the corresponding owner
  action. Its two projections recover the S1 run and owner walk.
* [couple](OpenBoxesMatch.lean) proves the converse for every completed
  payload run with the checked control shape, valid ownership plan and
  initialized owners. It constructs the matching walk by induction on
  the run. The proof uses ownership preservation to resume each
  sequence and to establish the next loop iteration's starting slots.
  It requires no receipt assumptions or arithmetic solver.
* [fromGoals](OpenBoxesVerified.lean) establishes termination, existence
  of a joint completion, and an equivalence between payload returns and
  joint completions for each admitted input. Every such completion
  satisfies the payload contract and drains **every** local owner slot.
  The separate safety result for arbitrary owner walks, including cuts,
  is retained. For the operational [stack](OpenLoansPaths.lean), only
  the initial invocation needs an admission hypothesis. Each reached
  routine has an admitted input and the same result theorem applies.

## Scope and limitations

The supported procedures take by-value words and `Box<u32>` arguments.
The model includes whole-box moves, forwarding, unboxing, drops,
control joins, ranked loops, early returns and decreasing self recursion.
The unit entry here is the empty stub. The theorem covers procedures
even if that entry makes no calls.

The two components share control and call replies. The owner action
models a call as one transfer. The callee has its own theorem at an
admitted input. There is no single global heap trace in this result.
It does not prove that every intermediate owner payload agrees with
the corresponding word slot, that storage is actually reclaimed, or
that a destructor implementation is correct. A move can leave historical
bits in the erased word store. The owner plan determines which slots
are live. Loans and boxes are separate profiles. Their arbitrary mixture,
field moves, arrays, slices, concurrency, general intrinsics, source
elaboration and correspondence to the Rust interpreter and verifier
remain open. Both the source releases and the overall assurance stage
remain S0.

## Qualified examples and controls

[Split](linear/split.mkt) has a byte-level [acceptance proof](OpenBoxesSample.lean).
For every triple of U32 inputs `x, y, n`, [selectedReturn](OpenBoxesSelect.lean)
constructs a successful joint execution returning `x` for a positive
`n` and `y` for zero. The positive branch executes the actual calls
to discard and pass. Both branches end with no remaining local owner.
This is an existence theorem for the selected result. The universal
result for all completed runs guarantees the contract and cleanup.

[Two decoded edits](OpenBoxesNegative.lean) omit or duplicate the drop
in discard while preserving contiguous site numbers. The single-drop
control is structurally accepted. Any package decoding to either edit
must fail the box checker.

| Release | Receipts | Operations exercised |
|---|---:|---|
| [Split](linear/split.mkt) | 2 | Forwarding, discard and early return |
| [Cycle](linear/cycle.mkt) | 3 | Loop with a three-move swap |
| [Recursion](linear/recursion.mkt) | 2 | Reversed arguments, cleanup and reassignment |

The [VM exercise](OpenBoxesVM.lean) checks every package with both
evidence file orders. Per package it rejects ten package or prelude
edits and three sequence mismatches. It also refuses all seven
canonical witnesses after zeroing their weights individually, for
46 negative checks in total.

[Production controls](open_cases/README.md) exercise the six false
goals from the previous linear examples and one corrupted evidence
file per release. Each false edit failed for the expected obligation.
The matching verifier rejected all three damaged releases with
`O0804`. The frontend refused three uses after move with `E0650`
and a repeated argument with `E0652`.
The [source edit helper](render/src/main.mkt) builds with the current
`KAMOTSU` or the `kamotsu` on PATH. The `--kamotsu` argument still selects
the pinned compiler for all frontend and release verdicts.

## Reproduction

From the repository root, set `evidence` to the directory containing
this archive's `boxes/` and the preceding `s1/` OpenLoans packet.
The offline comparison uses Python 3.12 and a Kamotsu built from this
checkout for the [sample and audit drivers](open_cases/README.md).
It reconstructs the source and evidence inventories and compares the
pinned report without Lean.

```sh
check_open_boxes() {
  python3.12 -OBS formal/lean/audit/S1/combined.py --stage boxes \
    --bundle target/services-02/qualification-sail-20261221/s1 \
    --parent target/services-02/qualification-inner-20261221/s1 \
    --loans "$evidence/s1" "$@"
}
check_open_boxes --archive "$evidence/boxes"
```

Put Lean 4.30.0 and `leanchecker` on `PATH`. Set `checked_loans`
to the OpenLoans replay tree described in [its guide](OPEN-LOANS.md#reproduction).
This mode trusts 319 prior objects after matching each regenerated
source. It builds and independently rechecks eight additional linear
imports and 16 new modules. Omit `--checked "$checked_loans"` to
rebuild all 343 modules.

```sh
ulimit -S -s 65520
work=$(mktemp -d)
check_open_boxes --releases "$evidence/boxes/releases" --checked "$checked_loans" \
  --work "$work/checked" --jobs 2
cmp "$work/checked/report.json" "$evidence/boxes/report.json"
```

To repeat the production controls and byte comparisons use the frozen
executables pinned by [loan_counter.py](loan_counter.py). Each fixture
was built, verified, rebuilt with its lock and verified again using
the unreviewed native release mode, with Lean and elan hidden.

```sh
python3.12 -OBS formal/lean/audit/S1/open_loans_release.py --family boxes \
  --kamotsu "$kamotsu" --observer "$observer" --out "$work/releases"
diff -qr "$work/releases" "$evidence/boxes/releases"
python3.12 -OBS formal/lean/audit/S1/open_loans_release.py --family boxes \
  --kamotsu "$kamotsu" --releases "$work/releases"
```

The incremental qualification took 211 seconds with two workers. Lean
and `leanchecker` rechecked all 24 modules beyond the OpenLoans parents.
The declaration audit checked 198 theorems in the 16 new modules,
allowing only `propext`, `Classical.choice` and `Quot.sound`. Six
transitive dependency checks include 28 required dependencies and
seven exclusions for `OpenBoxes.sound`. The scan of `selectedReturn`
requires the observed package acceptance, both paths, the paired
execution theorem and arithmetic replay.

The 43,788-byte report has SHA-256
`ae6f67501595626fcd6d87fee0661855fb09e43930eb0e6876ed763870939c1f`.
