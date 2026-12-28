
namespace Norito.Release.EncoderArray
open Norito.Release.ArrayWriteProgress
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option autoImplicit false

def wrapper : Array Nat := #@0@
def pc := @1@
def childPC := @2@

theorem covered (f : Flags) : certified wrapper pc childPC f = true := by
  rcases f with ⟨l,failed,marked,empty,ok⟩
  cases l <;> cases failed <;> cases marked <;> cases empty <;> cases ok <;> decide +kernel

/-- The caller supplies the exact payload arguments in the two private
    descriptors and X1/X2, then consumes its checked result tag and cursor. -/
inductive FullReturn (a : Args) (failed marked : Bool) : Nat → Prop where
  | beforeCall {n result}
      (ret : execute wrapper pc childPC (passed a failed marked) 50 (initial (passed a failed marked)) = some (n,result))
      (postcondition : result = post (passed a failed marked)) (skipped : result.calls = 0) : FullReturn a failed marked n
  | afterCall {n m result}
      (ret : execute wrapper pc childPC (passed a failed marked) 50 (initial (passed a failed marked)) = some (n,result))
      (postcondition : result = post (passed a failed marked)) (called : result.calls = 1)
      (effects : allEffects) (callee : NativeRuns linked .direct a .entry m (expected a)) : FullReturn a failed marked (n+m)

theorem nativeFinishes (a : Args) (failed marked : Bool) :
    ∃ cost, FullReturn a failed marked cost ∧ cost ≤ 50*a.count.toNat+91 := by
  let f := passed a failed marked
  have h := covered f
  unfold certified at h
  cases walk : execute wrapper pc childPC f 50 (initial f) with
  | none => simp [walk] at h
  | some pair =>
    obtain ⟨n,result⟩ := pair
    simp only [walk,Option.map_some,Option.getD_some,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨_,bound⟩,done_⟩ := h
    by_cases shut : failed = true
    ·
      have skipped : result.calls = 0 := by rw [done_]; simp [f,post,passed,shut]
      exact ⟨n,.beforeCall walk done_ skipped,by omega⟩
    · have open_ : failed = false := by cases failed <;> simp_all
      have called : result.calls = 1 := by rw [done_]; simp [f,post,passed,open_]; split <;> rfl
      obtain ⟨_,effects,m,callee,limit⟩ := Norito.Release.ArrayWriteProgress.nativeFinishes a
      exact ⟨n+m,.afterCall walk done_ called effects callee,by omega⟩

private def witness : Args := ⟨.dense,0,1,1,fun _ => 37⟩
def bad := wrapper.set! @3@ 0x910043e3
theorem wrongInputRejected :
    execute bad pc childPC (passed witness false false) 50 (initial (passed witness false false)) = none := by decide +kernel
theorem callerSkipsRejectedHandoff :
    certified bad pc childPC (passed witness true false) = true := by decide +kernel
end Norito.Release.EncoderArray
open Lean in
run_cmd do
  for n in [``Norito.Release.EncoderArray.nativeFinishes, ``Norito.Release.EncoderArray.wrongInputRejected] do
    for ax in ← collectAxioms n do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do throwError "unexpected axiom {ax}"
#print axioms Norito.Release.EncoderArray.nativeFinishes
