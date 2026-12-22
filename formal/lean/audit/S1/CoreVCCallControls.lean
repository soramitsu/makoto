import CoreVCCallExample
import CoreVCCallStrict
import CoreVCCallFlip

/-! Two regenerated programs with one false goal each. The stricter
precondition rejects an actual call. Reversed subtraction returns a
representable value violating the callee's promise and the caller's bounds. -/
namespace Makoto.S1.CoreVC.Calls
open Bridge Windows
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 50000000

namespace Distance

private def lit (k : Schema.IntTy) : Schema.Arg := .Value (.Const (.Int "1" k))
private def test (target dst : Nat) (args : List Schema.Arg) :=
  (invoke prog ranks 5 distance {} 3 ⟨dst,target,args⟩).isSome

theorem links :
    test 7 4 [lit .I8,lit .I8] = true ∧
    test 7 4 [lit .I8] = false ∧
    test 7 4 [lit .U8,lit .I8] = false ∧
    test 7 4 [.Shared ⟨0,[]⟩,lit .I8] = false ∧
    test 7 0 [lit .I8,lit .I8] = false ∧
    test 7 2 [lit .I8,lit .I8] = false ∧
    test 7 3 [lit .I8,lit .I8] = false ∧
    test 5 4 [lit .I8,lit .I8] = false ∧
    test 0 4 [lit .I8] = false ∧
    test 8 4 [] = false ∧ test 9 4 [] = false := by decide +kernel

theorem budgets :
    regenerate prog (fun _ => 0) 32 = none ∧ regenerate prog ranks 1 = none ∧
    direct prog 32 2 5 [-128,127] = none ∧
    (direct prog 32 3 5 [-128,127]).map Prod.snd = some 255 ∧
    (direct prog 32 3 5 [127,-128]).map Prod.snd = some 255 ∧
    (direct prog 32 3 5 [0,0]).map Prod.snd = some 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> core_refl

end Distance

namespace Strict

def distance := (prog.fns[5]?).get (by core_refl)
def distBody := (body distance).get (by core_refl)

theorem failure : Admitted distance distBody [0,0] ∧
    dispatch prog 32 3 5 [0,0] = none ∧
    (direct prog 32 3 5 [0,0]).map Prod.snd = some 0 := by
  refine ⟨⟨by change 2 = distance.params.length; core_refl,
    byte_frame (by core_refl) (by core_refl) (by unfold Byte; decide) (by unfold Byte; decide),?_⟩,
    by core_refl,by core_refl⟩
  rw [show distBody.pre = [] by core_refl]
  simp [TrueAt]

theorem unsound : ¬ Checked prog ranks 32 := by
  intro ok
  obtain ⟨_,_,_,done⟩ := body_correct (i := 5) ok (by core_refl) (by decide)
    (by core_refl) (by core_refl) _ failure.1
  have h := (done 32 3 (by decide) (by decide)).1
  rw [failure.2.1] at h
  contradiction

end Strict

namespace Flip

def distance := (prog.fns[5]?).get (by core_refl)
def distBody := (body distance).get (by core_refl)

theorem failure : Admitted distance distBody [0,1] ∧
    (dispatch prog 32 3 5 [0,1]).map Prod.snd = some (-1) ∧
    (direct prog 32 3 5 [0,1]).map Prod.snd = some (-1) ∧
    ∀ t, ¬ TrueAt t (some (-1)) distBody.post := by
  refine ⟨⟨by change 2 = distance.params.length; core_refl,
    byte_frame (by core_refl) (by core_refl) (by unfold Byte; decide) (by unfold Byte; decide),?_⟩,
    by core_refl,by core_refl,?_⟩
  · rw [show distBody.pre = [] by core_refl]
    simp [TrueAt]
  · rw [show distBody.post = [.bin .ge .result (.lit 0),.bin .le .result (.lit 255)]
      by core_refl]
    simp [TrueAt,eval,compute]

theorem unsound : ¬ Checked prog ranks 32 := by
  intro ok
  obtain ⟨t,v,answer,done⟩ := body_correct (i := 5) ok (by core_refl) (by decide)
    (by core_refl) (by core_refl) _ failure.1
  have val := failure.2.1
  rw [(done 32 3 (by decide) (by decide)).1] at val
  have eq : v = -1 := Option.some.inj val
  subst v
  exact failure.2.2.2 t answer.2.2.1

end Flip
end Makoto.S1.CoreVC.Calls
