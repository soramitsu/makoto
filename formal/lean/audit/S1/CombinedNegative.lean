import CombinedSelect

/-! Mutate real decoded calls before serialization. The rejection is
    structural, independent of the receipt digests and arithmetic. -/
namespace Makoto.S1.CoreVC.Native.Combined.Negative
open Sample
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000

def raw := (prog.fns[6]?).get (by core_refl)
def call (box : Schema.Operand) (dst src : Nat) (target := 5) :=
  let stmt : Schema.Stmt := ⟨.Call (some 5) (.Fn target)
    [.Value box,.Mut ⟨dst,[]⟩,.Shared ⟨src,[]⟩] [],0,raw.span⟩
  {prog with fns := prog.fns.set 6 {raw with body := some (stmt :: (raw.body.getD []).tail)}}

theorem original : (Linear.Combined.interpret (call (.Move 0) 2 3)).isSome = true := by core_refl

def invalid := [
  call (.Copy 0) 2 3,       -- copy a box
  call (.Move 1) 2 3,       -- consume the owner needed on the other branch
  call (.Move 3) 2 3,       -- move an ordinary scalar
  call (.Move 0) 2 2,       -- share an exclusive root
  call (.Move 0) 0 3,       -- borrow the owner being moved
  call (.Move 0) 3 2,       -- mutate the read-only root
  call (.Move 0) 2 3 7]     -- call the unit entry instead of the declared child

theorem rejected : invalid.all (fun p => (Linear.Combined.interpret p).isNone) = true := by
  core_refl

theorem refuse {p : Schema.Program} {n : Nat} {k : OpenLoans.Model} {src : List UInt8}
    {pkg : Published.Package} (bad : p ∈ invalid) (read : OpenLoans.Decoded pkg p) :
    General.check n k src pkg ≠ true := by
  have branch : invalid.all (fun p => !General.scalar p) = true := by core_refl
  have no : General.scalar p = false := by simpa using List.all_eq_true.mp branch p bad
  have fail : Linear.Combined.interpret p = none :=
    Option.isNone_iff_eq_none.mp (List.all_eq_true.mp rejected p bad)
  intro ok
  have evidence := (General.sound ok).2 p read
  rw [General.Guarantees,if_neg (by simp [no])] at evidence
  obtain ⟨_,_,good,_⟩ := evidence
  exact absurd (fail.symm.trans good.interpreted) (by simp)

#print axioms original
#print axioms rejected
#print axioms refuse
end Makoto.S1.CoreVC.Native.Combined.Negative
