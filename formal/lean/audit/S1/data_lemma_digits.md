# Norito payload writer laws

The linked Norito Core has three extra obligations at lemma calls. The
[checker](DataLemmaDigits.lean) recognizes each conclusion and requires
every hypothesis and binder type used by its proof. The numbers in the
rules identify free variables in the generated formulas. Changes to their
numbering can require a new comparison.

| Writer | Site | Consequence |
| --- | ---: | --- |
| `payload::put_le` | 9 | A byte update extends the base-256 digit sequence. |
| `payload::put_le` | 15 | On loop exit the bytes decode to the original bounded integer. |
| `payload::put_prefix` | 24 | A seven-bit digit with the high bit set extends the base-128 sequence. |

[DigitLaw.ofFollows](DataLemmaDigitsCore.lean) matches the recursive
bodies of `payload::capacity`, `payload::digits` and `payload::le_value`
in the linked program. Induction on the nonnegative width gives the
corresponding arithmetic interpretations for every meaning satisfying
the Core equations. The [arithmetic proof](DataLemmaDigitsMath.lean)
covers list replacement, division, the low-seven-bit mask, the marker
bit and reconstruction of the value. The derivation of each conclusion
uses the caller's hypotheses before the lemma call.

[DigitLaw.modelLaws](DataLemmaDigitsModel.lean) also exhibits a meaning
for the three observations needed at these sites. `localValid` gives
an instance of each accepted goal under that meaning. This local result
leaves the other 83 functions and off-domain equations open. Existence
of a meaning satisfying `Follows` for the entire package remains a
separate requirement. No validity claim about the original 2,810
obligations follows from the three extra proofs alone.

## Reproduce

Run from the repository root using Lean 4.30.0. Set `WORK` to a clean
[archive or libraries run](real_goals.md) for the pinned Norito release.
The observer relies on that run's canonical Core check. The following
commands rebuild the new modules against the checked imports.

```bash
set -e
out=$(mktemp -d)
export LEAN_PATH="$out:$(realpath "$WORK/lean")"
core=$(realpath "$WORK/inputs/norito.json")
cp formal/lean/audit/S1/DataLemmaDigits*.lean "$out/"
(
  cd "$out"
  for m in DataLemmaDigitsMath DataLemmaDigitsCore DataLemmaDigits DataLemmaDigitsModel
  do
    lean -j1 -s131072 -M6800 -DwarningAsError=true -o "$m.olean" "$m.lean"
    leanchecker "$m"
  done
  lean -j1 -s131072 -M6800 -DwarningAsError=true --run DataLemmaDigitsTests.lean "$core"
)
```

The [observer](DataLemmaDigitsTests.lean) requires the exact three sites
above. All three passed on the pinned library. For each site it checked
seven refusals by removing hypotheses, removing binder types, changing
the claim, changing the obligation class and swapping the branches in
each of the three defining equations separately.
