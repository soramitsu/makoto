import SpanRows
import SpanHeap
namespace Norito.Release.TextRows
open SpanRows
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

MACHINE_TABLE

def modeWidth (layout used : Nat) :=
  if layout = 0 then 8 else if used < 128 then 1 else nativeWidthLoop used 1

theorem sameWidth (layout used : Nat) : modeWidth layout used = machineWidth (layout != 0) used := by
  by_cases fixed : layout=0 <;> simp [modeWidth,machineWidth,fixed]

def nativeByte (layout used j : Nat) : BitVec 8 :=
  if layout = 0 then
    if j = 0 then BitVec.ofNat 8 used else if j = 1 then BitVec.ofNat 8 (used/256) else 0
  else BitVec.ofNat 8 (octet ((digits[modeWidth layout used-1]!)[j]!) used)

def reached (layout used pos lim dst src : Nat) :=
  let w := modeWidth layout used
  (if layout=0 then 8≤lim-pos else prefixTable[w-1]! used pos lim) ∧
  (if used=0 then zeroCopy dst lim (pos+w) src used used else positiveCopy dst lim (pos+w) src used used)

theorem admitted (layout used pos lim dst src : Nat) (small : used < 65536)
    (fit : pos + modeWidth layout used + used ≤ lim)
    (mapped : dst+lim < 2^64 ∧ src+used < 2^64)
    (sep : src+used ≤ dst ∨ dst+lim ≤ src) :
    reached layout used pos lim dst src ∧
    ∀ j < modeWidth layout used, nativeByte layout used j = byte (layout != 0) used j := by
  have transfer : (if used=0 then zeroCopy dst lim (pos+modeWidth layout used) src used used
     else positiveCopy dst lim (pos+modeWidth layout used) src used used) := by
    split
    · exact bulk_1_0 dst lim _ src used used mapped.1 mapped.2 (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact bulk_1_1 dst lim _ src used used mapped.1 mapped.2 (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases fixed : layout=0
  · subst layout
    have w : modeWidth 0 used = 8 := rfl
    refine ⟨⟨by simpa [w] using (show 8≤lim-pos by omega),transfer⟩,?_⟩
    intro j lt
    change j<8 at lt
    apply BitVec.eq_of_toNat_eq
    change (nativeByte 0 used j).toNat = (byte false used j).toNat
    rw [exactByte false used j (by omega) (by exact lt)]
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 by omega) with h|h|h|h|h|h|h|h
    all_goals subst j; simp [nativeByte,SpanPrefix.digit] <;> omega
  · have mode : (layout != 0) = true := by simp [fixed]
    have ww : modeWidth layout used = machineWidth true used := by rw [sameWidth,mode]
    have bind (k : Nat) (within : modeWidth layout used = k) (rank : 1 ≤ k ∧ k ≤ 3) :
        ∀ j < k, nativeByte layout used j = byte (layout != 0) used j := by
      intro j _
      have whole : machineWidth true used = k := ww ▸ within
      rcases (show k=1 ∨ k=2 ∨ k=3 by omega) with h|h|h
      all_goals rw [h] at within whole; simp [nativeByte,byte,within,whole,mode,fixed,digits,lanes]
    have cut (k : Nat) (positive : 0<k) (low : k=1 ∨ 128^(k-1) ≤ used) (high : used < 128^k) :
        modeWidth layout used=k := by
      rw [ww,width]
      exact SpanPrefix.groups_range used k positive low high
    by_cases first : used < 128
    · have k := cut 1 (by decide) (by simp) first
      refine ⟨⟨?_,transfer⟩,?_⟩
      · simp only [if_neg fixed,k]
        exact text1 used pos lim (by omega) (by omega) (by omega) (by omega)
      · simpa [k] using bind 1 k (by decide)
    · by_cases second : used < 16384
      · have k := cut 2 (by decide) (by right; omega) second
        refine ⟨⟨?_,transfer⟩,?_⟩
        · simp only [if_neg fixed,k]
          exact text2 used pos lim (by omega) (by omega) (by omega) (by omega)
        · simpa [k] using bind 2 k (by decide)
      · have k := cut 3 (by decide) (by right; omega) (by omega)
        refine ⟨⟨?_,transfer⟩,?_⟩
        · simp only [if_neg fixed,k]
          exact text3 used pos lim (by omega) (by omega) (by omega) (by omega)
        · simpa [k] using bind 3 k (by decide)
end Norito.Release.TextRows
