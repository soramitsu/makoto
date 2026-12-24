import BoxAgreement
import OpenBoxesSelect

/-! The actual Split package and two mispaired move checks. -/
namespace Makoto.S1.CoreVC.Native.BoxAgreement
open Bridge
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

open OpenBoxes.Sample
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000

theorem covering : OpenBoxes.Sample.table.all Linear.Agreement.item = true := by core_refl

theorem acceptedSplit : check Example.kernel preludeBytes pkg = true := by
  have h : extra pkg = some true := by
    change (do
      let tree ← Verify.parse 256 octets
      let p ← Schema.decode tree
      let t ← Linear.interpret p
      return t.all Linear.Agreement.item) = some true
    simp only [parsed,decoded,interpreted,covering,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  simp only [check,accepted,h,Option.getD_some,Bool.and_self]

theorem path (x y n : Int) (hx : wf x) (hy : wf y) (hn : wf n) :
    ∃ out g owners, Linear.Agreement.CompleteTrace OpenBoxes.Sample.table 7 branch (initial [x,y,n]) out
        (if n > 0 then x else y) g owners ∧ g ∧ ∀ i, owners i = none := by
  have all := (checked acceptedSplit projected interpreted).procedures 7 branch (initial [x,y,n])
    OpenBoxes.Sample.position.1 (everyWord x y n hx hy hn).admitted
  obtain ⟨out,g,run⟩ := selects x y n hx hy
  obtain ⟨owners,j⟩ := (all.exactReturn _ _ _).mp run
  obtain ⟨valid,_,_,done⟩ := all.post _ _ _ _ j
  exact ⟨out,g,owners,j,valid,done⟩

open Linear.Agreement
theorem controls :
    effect [0,1,2] (.put 0 2 (.reg 0)) (.move 0 2) = true ∧
    effect [0,1,2] (.put 0 2 (.reg 0)) (.move 1 2) = false ∧
    effect [0,1,2] (.put 0 2 (.reg 0)) (.move 0 1) = false ∧
    effect [0,1,2] (.put 0 2 (.num 3)) (.send [] none) = false ∧
    checkCall [0,1] (some 1) [] (.send [] (some 1)) = true ∧
    checkCall [0,1] (some 1) [] (.send [] (some 0)) = false := by decide +kernel

#print axioms covering
#print axioms acceptedSplit
#print axioms path
#print axioms controls
end Makoto.S1.CoreVC.Native.BoxAgreement
