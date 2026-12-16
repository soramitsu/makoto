import LifetimeFailureImage

/-!
Run the reservation epilogue with the same instruction interpreter
as the bounded caller. Words 154 through 159 are common to both
returns. Read the four pairs from memory after the destructor on
failure. Each load uses the original SP. The final ADD advances SP
once, and RET uses the link just loaded from the last saved word.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Lifetime.Failure
open NiuePay.Batch ColumnMemory
open DescriptorMemory (Regs)
open Bridge.Exit (loadPair)
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
set_option format.width 200

def leave (y : Regs) (m : Memory) : Option Bridge.Exit.Return :=
  Bridge.Exit.leave (words.drop 5) y m

/-- Register number by slot in the save area at SP+224. -/
def savedReg : Nat → Nat
  | 0 => 28
  | 1 => 27
  | 2 => 22
  | 3 => 21
  | 4 => 20
  | 5 => 19
  | 6 => 29
  | _ => 30

theorem loads (y : Regs) (m : Memory) :
    leave y m = (do
      let get := fun i => read64 m (offset (y 31) (224+8*i))
      let fp ← get 6
      let lr ← get 7
      let x20 ← get 4
      let x19 ← get 5
      let x22 ← get 2
      let x21 ← get 3
      let x28 ← get 0
      let x27 ← get 1
      let z := loadPair y 29 30 fp lr
      let z := loadPair z 20 19 x20 x19
      let z := loadPair z 22 21 x22 x21
      let z := loadPair z 28 27 x28 x27
      return ⟨Bridge.Exit.put z 31 (offset (y 31) 288),lr,m⟩) := by rfl

theorem restored (y x : Regs) (m : Memory)
    (saves : ∀ i, i < 8 → read64 m (offset (y 31) (224+8*i)) = some (x (savedReg i))) :
    ∃ z, leave y m = some z ∧ z.regs 31 = offset (y 31) 288 ∧ z.pc = x 30 ∧
      (∀ i, i < 8 → z.regs (savedReg i) = x (savedReg i)) ∧ z.mem = m := by
  rw [loads]
  dsimp only
  rw [saves 6 (by decide),saves 7 (by decide),saves 4 (by decide),saves 5 (by decide),
      saves 2 (by decide),saves 3 (by decide),saves 0 (by decide),saves 1 (by decide)]
  refine ⟨_,rfl,rfl,rfl,?_,rfl⟩
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h|h|h|h|h|h|h|h <;> subst i <;> rfl

#print axioms loads
#print axioms restored
end NiuePay.A64.Deferred.Capture.Projection.Lifetime.Failure
