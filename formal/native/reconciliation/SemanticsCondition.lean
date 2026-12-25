import SemanticsBodies
import EntryCondition
import TrajectoryRefl

/-! The compiled AArch32 condition test, run through the seven functions it
calls, for all 256 combinations of the four flags and the condition field.
The other registers and the slots of the caller stay symbolic. -/
namespace NiuePay.SemanticsCondition
open SemanticsMachine SemanticsImage SemanticsBodies
set_option autoImplicit false
set_option maxRecDepth 65536

abbrev Passed := "zConditionPassed"

/-- Flag `k` of the packed NZCV value in the low four bits of `i`. -/
def flag (i k : Nat) : Word := BitVec.ofNat 64 (i / 2^k % 2)

/-- NZCV in the low four bits of `i`, the condition above them. -/
def state (el el0 pan event : Word) (i : Nat) : Cells :=
  globals (flag i 1) (flag i 2) (flag i 0) (flag i 3) el el0 pan event (BitVec.ofNat 64 (i / 16))

def bit (b : Bool) : Word := if b then 1 else 0

/-- An odd condition below 15 also calls `not`, which takes one more slot. -/
def odd (i : Nat) : Nat := if i / 16 % 2 = 1 ∧ i / 16 ≠ 15 then 1 else 0

def grown (s : Cells) (old : List (Option Cell)) (n : Nat) : Cells := ⟨s.glob,old ++ List.replicate n none⟩

section
variable (text : Nat → Word) (el el0 pan event : Word) (a b c d e f g : Option Cell)

def held (old : List (Option Cell)) (i : Nat) : Res (Word × Cells) :=
  .ok (bit (Condition.model (i % 16) (i / 16)),grown (state el el0 pan event i) old (55 + odd i))

theorem passed_seven : (List.range 256).map (fun i => invoke (cells 80) (program text) 40 4 Passed [0]
      ⟨(state el el0 pan event i).glob,[a,b,c,d,e,f,g]⟩) =
    (List.range 256).map (held el el0 pan event [a,b,c,d,e,f,g]) := by kernel_refl

theorem passed_five : (List.range 256).map (fun i => invoke (cells 80) (program text) 40 4 Passed [0]
      ⟨(state el el0 pan event i).glob,[a,b,c,d,e]⟩) =
    (List.range 256).map (held el el0 pan event [a,b,c,d,e]) := by kernel_refl
end

#print axioms passed_seven
#print axioms passed_five
end NiuePay.SemanticsCondition
