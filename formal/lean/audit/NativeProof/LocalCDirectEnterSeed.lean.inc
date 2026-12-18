import LocalCDirectEnterAgain
import LocalCDirectEnterCases

/-!
A closed example for the projected append. The resident byte lives at
8208, the new entry at 8216 and the fresh query at 8192. In particular
a hit must compare two distinct allocations.
-/
namespace NativeProof.LocalCEnter.Cases
open LocalCFrame (Byte Visible Memory)
open LocalCPrepare (Static Answer clock)
open LocalStdioEffects (initial)
open LocalCLookup.Example (diff)

def pub : Visible := fun _ => true

def heap : Memory := fun i =>
  if 8192 ≤ i ∧ i < 8208 then .freed else
  if i = 6960 ∨ i = 216 then .byte 1 else .byte 0

def value : List Byte := List.replicate 24 0
def ids : List Byte := 3 :: List.replicate 15 0

theorem allocated : Static pub heap := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro i hi
  simp only [heap,Nat.zero_add, Nat.not_le.mpr hi, false_and, if_false]
  split <;> nofun

theorem ready : LocalCPrepare.First pub heap 1 := by
  refine ⟨allocated,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  · intro i hi
    simp [heap,show ¬8192 ≤ 64+i by omega,show 64+i ≠ 6960 by omega,show 64+i ≠ 216 by omega]
  · intro i hi
    simp [heap,show ¬8192 ≤ 256+i by omega,show 256+i ≠ 6960 by omega,show 256+i ≠ 216 by omega]
  · intro i lo hi
    simp [heap,lo,hi]

theorem operands : LocalCEntry.Operands pub heap 8216 8208 2 [0] value ids := by
  refine ⟨allocated,by decide,by decide,by decide,fun _ _ => rfl,?_,by decide,
    by decide,by decide,by decide,fun _ _ => rfl,?_,rfl,by decide,rfl,rfl⟩
  · intro i _
    simp [heap,show ¬8216+i < 8208 by omega,show 8216+i ≠ 6960 by omega,show 8216+i ≠ 216 by omega]
  · intro i hi
    have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    exact ⟨0,rfl⟩

theorem repeatKey (p : LocalCEvaluation.Policy) :
    let q := seeded pub 8216 8208 2 [0] value ids []
    Checked pub p heap initial initial (plain pub q order)
      (observed pub q order (clock [0] []) diff) (fun t => Answer pub t [0] 1 0 1) :=
  again (val := []) p order (fun _ _ => rfl) rfl unequal operands ready (by decide) (by decide) (fun _ => rfl)

run_cmd do
  checkNativeProofAxioms ``allocated
  checkNativeProofAxioms ``ready
  checkNativeProofAxioms ``operands
  checkNativeProofAxioms ``repeatKey

end NativeProof.LocalCEnter.Cases
