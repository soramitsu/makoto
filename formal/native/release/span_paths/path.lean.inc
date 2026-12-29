import SpanRows
namespace Norito.Release.SpanPath
open SpanRows
set_option linter.unusedVariables false
CONDITIONS
def prefixTable : List (Int → Int → Int → Prop) := [prefix0,prefix1,prefix2,prefix3,prefix4,prefix5,prefix6,prefix7,prefix8,prefix9,prefix10]
def reached (out lim pos src n : Nat) (c : Bool) :=
  let w := machineWidth c n
  (prefixTable[if c then w else 0]! n pos lim) ∧
  (if n=0 then copy0 out lim (pos+w) src n n else copy1 out lim (pos+w) src n n)
theorem admitted (out lim pos src n : Nat) (c : Bool) (bounded : n < 2^64)
    (fits : pos+machineWidth c n+n ≤ lim)
    (mapped : out+lim < 2^64 ∧ src+n < 2^64)
    (sep : src+n ≤ out ∨ out+lim ≤ src) : reached out lim pos src n c := by
  constructor
  · cases c
    · exact path0 n pos lim (by omega) (by omega) (by omega) (by change pos+8+n ≤ lim at fits; omega)
    · change prefixTable[machineWidth true n]! n pos lim
      rw [width]; change prefixTable[SpanPrefix.groups n]! n pos lim
      rw [width] at fits
      change pos+SpanPrefix.groups n+n ≤ lim at fits
BY_WIDTH
  · by_cases zero : n=0
    · rw [if_pos zero]
      exact bulk_0_0 out lim _ src n n mapped.1 mapped.2 (by omega) (by omega) (by omega) (by omega) zero
    · rw [if_neg zero]
      exact bulk_0_1 out lim _ src n n mapped.1 mapped.2 (by omega) (by omega) (by omega) (by omega) (by omega)
end Norito.Release.SpanPath
