# Caller slots during nested exclusive loans

`LoanVacancy` extends the [coupled machine](LOAN-MACHINE.md). It proves a
relationship between a proof model with a frozen, inactive caller and an
interpreter where each outstanding ordinary exclusive whole-root argument
leaves a vacant caller slot. The files use the namespace
`Makoto.S1.Loans.Nested.Borrow.Joint.Vacancy`.

## Guarantees

**Restoration.** After the ordinary argument reads, moves, separation and
index checks, `erase` maps every directly transferred exclusive root to
`none`. It leaves other slots alone. A projected field or window needs its
enclosing object for writeback. A vector lent as a slice needs its backing
length and capacity. Such roots stay in the inactive frame. The theorem
`ordered` quantifies over the entire loan list, every supported reply and
every permutation. It proves equality of the full restored frames,
including slots unrelated to the calls. The proof uses separation to
exclude competing users of a whole root. It proves stability for indices
and endpoints while those roots are vacant.

**Transitions.** The new `perform` pushes the frame with vacancies.
The unmodified pop function reads that actual saved frame. It has no
separate original-frame input. `edge` proves agreement at each transition.
`paths` proves both directions for every finite prefix originating in a
checked coupled execution. `progress` proves that every reachable saved
frame has every required vacancy. Each nonterminal state admits the next
verified step for every permitted restoration order. `agree`, `follows`
and `total` prove uniqueness under different schedules, equality of the
executed transition sequences after erasure, and the exact end step.

**Combined production release.** The theorem `count` uses
`Sequence.Certificates.Link.Combined.closed` for indexed borrowing and
[`LoanWeights.safe`](LOAN-WEIGHTS.md) for the scalar machine. The dependency
audit walks the actual proof terms. It checks those two links and rejects
reuse of the old composed execution or the previous scalar certificates.
For each byte input, all four row values and every permitted schedule,
the coupled execution returns that byte and restores the same array frame
as the validated logical execution. On every positive input there is a
pop within the first sixteen transitions with a matching pending frame whose
array slot is vacant. The pop returns the predecessor and the checked
array update. At zero, the standalone scalar Count loop has no step call.

This concerns the observable slot semantics of `Frame`, a function from
a slot index to an optional value. It makes no memory-reclamation claim
about the representation of closures or native stack bytes. It applies
to the coupled scalar and borrower interpreter. Calls inside a borrower
still use the checked sequence interpreter. The mixed production call
sites and their exact Core slot numbers have separate proofs. General
source lowering, unrestricted ownership, arbitrary destruction and
concurrent mutation remain open.

## Measured checks

* Lean and `leanchecker` rechecked five proof modules against 434
  source-matched previously checked modules. The audit covered 48 theorem
  declarations and permits propositional extensionality, quotient soundness
  and classical choice.
* A single kernel example mixes two whole-root transfers, a vector lent
  as a whole slice, a range and an adjacent element in one array, a shared
  read and a consumed move. Three writeback orders restore the expected
  values. Seven negative controls reject a missing reply, wrong slice or
  window length, duplicate formal, overlapping subplaces, mutable endpoint
  and a conflicting move.
* The Lean VM compared the old and new entry executions after every
  transition under ordinary, reversed and alternating schedules. Each run
  took 4,785 steps and made 266 returns. The test observed 5,832 vacant
  caller slots across the steps, with a peak of two simultaneous loans.
  It checked both the active array and each pending key. These counts are
  repeated observations during the run.

## Reproduction

Use Lean and `leanchecker` 4.30.0 on `PATH`, Python 3.12 and Kamotsu
from this checkout. Set `packet` to the extracted `qualification-sail-20261221` directory
and `artifacts` to the directory containing `combined`, `rebase`,
`weights` and `vacancy`. Run the offline comparison and the full fresh
build as follows.

```sh
s1=formal/lean/audit/S1
work=$(mktemp -d)
if [ "$(uname)" = Darwin ]; then ulimit -S -s 32768; fi
python3.12 -OB "$s1/loan_counter_rebase.py" --stage vacancy --bundle "$packet/s1" \
  --combined "$artifacts/combined" --rebase-observed "$artifacts/rebase/observed.json.gz" \
  --observed "$artifacts/weights/observed.json.gz" \
  --check-report "$artifacts/vacancy/report.json" --emit "$work/sources"
python3.12 -OB "$s1/loan_counter_rebase.py" --stage vacancy --bundle "$packet/s1" \
  --combined "$artifacts/combined" --rebase-observed "$artifacts/rebase/observed.json.gz" \
  --observed "$artifacts/weights/observed.json.gz" \
  --report "$work/report.json" --jobs 2
cmp "$work/report.json" "$artifacts/vacancy/report.json"
```

The first command validates the pin and regenerates the release projections
and Lean sources without executing Lean. To repeat the measured run, supply
`--checked-dependencies DIR` to the second command for each checked source
and object tree covering Count, ownership, the coupled machine, rebase,
expanded claims and scalar weight replay. That mode checks every parent
source and trusts the matching compiled objects.
