# Ledger snapshot laws

[DataLemmaSum](DataLemmaSum.lean) checks the single recursive Core body
for `sum`. For this body, `SumLaw.follows` constructs an interpretation for
all argument lists, including inputs outside the source type. The proof of
`SumLaw.valid` works for any interpretation satisfying the Core equations.
It derives the replacement index bound from the actual hypotheses before
applying the list-sum identity.

Use the `lean` directory from a clean [real-package run](real_goals.md)
containing the acceptance programs. It must contain the matching imported
modules, including `DataGoalMeaning.olean`. Run from the repository root
with Lean 4.30.0 on the path and `WORK` set to that run's directory.

```bash
set -e
out=$(mktemp -d)
export LEAN_PATH="$out:$(realpath "$WORK/lean")"
a=formal/lean/audit/S1
cp "$a"/DataLemmaSum{,Tests}.lean "$out/"
core=$(realpath "$WORK/inputs/ledger.json")
(
  cd "$out"
  lean -j1 -s131072 -M6800 -DwarningAsError=true -o DataLemmaSum.olean DataLemmaSum.lean &&
  leanchecker DataLemmaSum &&
  lean -j1 -s131072 -M6800 -DwarningAsError=true --run DataLemmaSumTests.lean "$core"
)
```

The [observer](DataLemmaSumTests.lean) decodes canonical Core and checks
both generated `lemmaLaw` goals of `ledger::transfer` at sites 21 and 22.
It requires ten refusals. For each goal it removes the hypotheses, sets
the conclusion to false, changes the obligation class, replaces the new
balance by a constant and changes the base case of `sum`. The additional
laws have their own proofs. The 37 original Ukehi obligations for
`transfer` still require their own validity checks.
