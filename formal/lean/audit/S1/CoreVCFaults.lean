import CoreVCExamples
import CoreVCAssert
import CoreVCNarrow
import CoreVCOver

/-! A false obligation is not in general a witness to a runtime fault.
For each source edit, give an admitted input and reduce the independent
Core executor on the actual decoded function. -/
namespace Makoto.S1.CoreVC
open Bridge
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

def Fault (prog : Schema.Program) (i : Nat) (args : List Int) :=
  ∃ f b, prog.fns[i]? = some f ∧ body f = some b ∧ Admitted f b args ∧
    execute f 64 b.stmts (initial args) = none

theorem unsound_program {prog : Schema.Program} {i : Nat} {args : List Int}
    (localFn : 5 ≤ i) (nonEntry : (prog.entry == some i) = false)
    (fault : Fault prog i args) : ¬ Checked prog 64 := by
  rintro ⟨_,all⟩
  obtain ⟨f,b,atFn,decoded,adm,failed⟩ := fault
  have correct := all i f atFn
  simp only [if_neg (Nat.not_lt.mpr localFn),nonEntry,Bool.false_eq_true,if_false] at correct
  obtain ⟨other,read,run⟩ := correct.2
  cases Option.some.inj (read.symm.trans decoded)
  obtain ⟨s,v,done⟩ := run args adm
  cases failed.symm.trans (done 64 (Nat.le_refl _)).1

namespace Assert
private def fn : Schema.Func := (prog.fns[5]?).get (by core_refl)
private def block : Body := (body fn).get (by core_refl)

theorem fault : Fault prog 5 [99] ∧ ¬ Checked prog 64 := by
  have bad : Fault prog 5 [99] := by
    refine ⟨fn,block,by core_refl,by core_refl,⟨by core_refl,
      frame_one (k := .num .I32) (by core_refl) (by decide),?_⟩,by core_refl⟩
    rw [show block.pre = [] by core_refl]
    simp [TrueAt]
  exact ⟨bad,unsound_program (by decide) (by core_refl) bad⟩
end Assert

namespace Narrow
private def fn : Schema.Func := (prog.fns[5]?).get (by core_refl)
private def block : Body := (body fn).get (by core_refl)

theorem fault : Fault prog 5 [32768] ∧ ¬ Checked prog 64 := by
  have bad : Fault prog 5 [32768] := by
    refine ⟨fn,block,by core_refl,by core_refl,⟨by core_refl,
      frame_one (k := .num .I32) (by core_refl) (by decide),?_⟩,by core_refl⟩
    rw [show block.pre = [] by core_refl]
    simp [TrueAt]
  exact ⟨bad,unsound_program (by decide) (by core_refl) bad⟩
end Narrow

namespace Over
private def fn : Schema.Func := (prog.fns[6]?).get (by core_refl)
private def block : Body := (body fn).get (by core_refl)

theorem fault : Fault prog 6 [255,1] ∧ ¬ Checked prog 64 := by
  have bad : Fault prog 6 [255,1] := by
    refine ⟨fn,block,by core_refl,by core_refl,⟨by core_refl,
      frame_two (k := .num .U8) (by core_refl) (by core_refl)
        (by decide) (by decide),?_⟩,by core_refl⟩
    rw [show block.pre = [.bin .le (.bin .add (.localVar 0) (.localVar 1)) (.lit 256)]
      by core_refl]
    simp [TrueAt,eval,compute,initial]
  exact ⟨bad,unsound_program (by decide) (by core_refl) bad⟩
end Over

end Makoto.S1.CoreVC
