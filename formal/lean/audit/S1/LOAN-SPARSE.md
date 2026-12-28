# From the 27 published statements to the nested return

The second [counter](LoanNested.mkt) runs a scalar loop with nested
borrowed calls. Its [control proof](LOAN-CONTROL.md) supplies a rule
for arbitrary decoded blocks with sufficiently strong local conditions.
This audit derives the conditions at the actual count and step sites.

## What the proof uses

1. [The binding](LoanNestedFinal.lean) reads the 27 statements as
   proposition types from the manifest checked against the Ofuda,
   Core, base and evidence digests. All 27 canonical payloads are read
   in order. The first 16 retain the indexed borrower claims, including
   the two nested slice selectors at positions 9 and 10. The remaining
   11 use the release's scalar counter and helper statements. Six
   changes to `False` at positions 1, 16, 17, 18, 19 and 27 were rejected.
2. [The sparse theorem](LoanNestedSparse.lean) uses the original
   successful checker calls. It accepts a smaller branch list only
   when rebuilding the host calls yields exactly the same ordered
   cells, multipliers and column counts. It uses `MixedReceipt.accepted`
   and `DirectAffineGoal.accepted_refutes` to rule out counterexamples.
   The comparison covers 426 observed rows, 48 nonzero weights
   and 16 calls. No new weights are searched.
3. [The Makoto generator](loan_cases/src/support.mkt) makes a separate Lean lemma
   for each of 44 supported rows using just its indicated premise,
   resolved guard or counterexample inequality. Zero coefficients in
   every nonscalar column are checked. The proof for each branch
   supplies its row lemmas to the checker result. The four constant
   contradictions have separate explanations below. The second
   proof of the suffix does not rely on the 11 earlier arithmetic proofs.
4. [Entry, call, update and return](LoanNestedSteps.lean) use real
   arrays of byte records and the writeback values to prove all the
   aggregate premises. [The two paths](LoanNestedEdges.lean) apply
   distinct preservation and rank claims to the normal and labeled
   continue exits. In a live iteration the input is positive. The
   inner test therefore succeeds, after which the positive remaining
   count selects the extra dispatch and break. The other path continues
   the outer loop. The inner loop has no back edge.
5. [The derivation](LoanNestedDerive.lean) obtains typed conditions,
   [the family theorem](LoanNestedFamily.lean) permits arbitrary
   compositions at the abstract control level, and
   [the application](LoanNestedUsed.lean) uses the first 16 statements
   for the borrower graph and the suffix for execution. The five
   rejection results rule out an escaping break, a jump too far,
   a return, loss of the total and a loop with an unchanged true guard.
6. [The final receipt](LoanNestedEvidence.lean) joins the two parts.
   [The specification reader](LoanNestedContracts.lean) checks the
   decoded preconditions, postconditions, invariants and decreases
   expressions. [The return theorem](LoanNestedPost.lean) evaluates the
   count postcondition on the actual result, relates the outer rank to
   the declared local, and checks the step return on its stated domain.
   The earlier seven-slot count is also checked against its declaration.
7. [The combined theorem](LoanNestedPackage.lean) exposes all guarantees
   for one Core projection. The borrower statements establish
   `Sequence.Entire`. The scalar suffix and independently established
   service semantics give `Good`. The helper's physical decrement
   is proved by the call model. The guard proof supplies its precondition,
   and the rank statement requires the related frames at a back edge.

| Position | Source obligation | Calls | Rows with nonzero weights |
| --- | --- | ---: | ---: |
| 17 | Outer entry | 2 | 6 |
| 18 | Preservation after inner exit | 1 | 1 |
| 19 | Rank after inner exit | 1 | 4 |
| 20 | Step precondition | 1 | 1 |
| 21 | Increment fits u16 | 2 | 6 |
| 22 | Inner entry | 2 | 14 |
| 23 | Preservation on continue | 1 | 1 |
| 24 | Rank on continue | 1 | 4 |
| 25 | Count result | 2 | 6 |
| 26 | Decrement fits u8 | 2 | 4 |
| 27 | Step result | 1 | 1 |

Positions 18, 20, 23 and 27 each emit one constant negative row.
That row by itself cannot explain why the source statement is true.
Positions 18 and 23 follow from premise 29, position 20 follows from
premises 14 and 15, and position 27 follows from premise 7. The audit
checks both these direct implications and the recorded constant calls.
For the rank claims the nonnegative part follows from the original
domain. The sparse witnesses establish strict decrease.

## Reproduction

The [Makoto binding driver](loan_cases/src/binding.mkt) specializes 20 support
modules, generates six altered claims and checks both proof split points.
Run `sh formal/lean/audit/S1/loan_cases/check.sh` for the local comparisons.
Add `--rust` to check the interpreter traces from all three releases.

Set `prior` to the extracted Sail qualification, `packet` to the
dispatch qualification, and `work` to a fresh scratch directory.
Run these comparisons without a Lean installation.

~~~sh
x=formal/lean/audit/S1
s="$packet/s1"
python3.12 -OBS "$x/loan_nested_sparse.py" --stage binding --bundle "$prior/s1" \
  --combined "$s/combined" --nested "$s/nested" \
  --observed "$s/nested-observed.json.gz" --archive "$s/binding"
for part in flow sparse; do
  python3.12 -OBS "$x/loan_nested_sparse.py" --stage "$part" --bundle "$prior/s1" \
    --dispatch "$s" --archive "$s/$part"
done
~~~

For a new kernel check put Lean and leanchecker 4.30.0 on the path.
The commands below start from source. The last one reuses the previous
command's checked objects after matching every source. Omit `--checked`
to compile the entire dependency graph again.

~~~sh
if [ "$(uname)" = Darwin ]; then ulimit -S -s 65520; fi
python3.12 -OBS "$x/loan_nested_sparse.py" --stage binding --bundle "$prior/s1" \
  --combined "$s/combined" --nested "$s/nested" \
  --observed "$s/nested-observed.json.gz" --jobs 2 --work "$work/binding"
python3.12 -OBS "$x/loan_nested_sparse.py" --stage flow --bundle "$prior/s1" \
  --dispatch "$s" --jobs 2 --work "$work/flow"
python3.12 -OBS "$x/loan_nested_sparse.py" --bundle "$prior/s1" \
  --dispatch "$s" --jobs 2 --checked "$work/flow" --work "$work/sparse"
cmp "$work/flow/report.json" "$s/flow/report.json"
cmp "$work/sparse/report.json" "$s/sparse/report.json"
~~~

The recorded binding used 443 previously checked objects and rechecked
25 modules with 490 audited theorem declarations. Its report includes
the number of reused objects. The complete flow replay used 461 objects
from the [516-module source rebuild](LOAN-COLD.md) plus 49 independently
rebuilt modules. It audited 88 declarations in six new modules.
The sparse replay used those 510 modules and checked 16 additional
modules with 214 audited declarations. From `nested_post` the transitive
walk visited 15,818 declarations. It required 35 dependencies, including
the seven nonconstant original checker verdicts, and excluded 15
alternative paths such as the independent arithmetic proofs and the
earlier execution conclusion. From `all_inputs` a second walk visited
15,852 declarations and required 47 dependencies with the same 15
exclusions. The negative controls change
a column count, a constant sign, a branch and a multiplier.

## First open work

The sparse audit supplies the origin of each active row explicitly for
this release. Automating and proving that association for arbitrary
generated obligations is still required. The family theorem needs the
indicated decoded shape, service graph and scalar facts. It does not
claim every substitution produces the same Ukehi inventory. The raw family
emitter can form trees whose straight-line blocks would be merged
or reassociated by the reader. Only instances with a proved decoding
equality yield execution results. The
execution theorem uses a functional model with a specified interface.
The production runtime, unrestricted borrowing and moves, destruction,
concurrency and host calls still require general refinement proofs.
