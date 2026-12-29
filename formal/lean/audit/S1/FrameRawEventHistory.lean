import FrameRawEventStep
import FrameRawLimit

/-! Compare the event paths with the ordinary source-value executor.
    Any amount of unused iteration fuel is permitted after return.
    No type assumptions about individual transitions are required. -/

namespace NativeProof.Frames.Raw.Events
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
open Storage.Memory Storage.Memory.Events
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

open RuntimeRefinement

variable {p : Program} {fs : Signatures} {f : TypedFn} {m : Storage.Machine}
    {fuel ticks n : Nat} {answer : Bool} {x : World} {calls : Calls} {c w : List Nat}

private theorem stopped (fuel n : Nat) (v : Value) (s : Storage.Locals) :
    verdict p fuel (.returned n v s) = some (ticks,answer) ↔
    ∃ iters ≤ fuel, ∃ finals, run p iters (.returned n v s) = some (.returned ticks (.flag answer) finals) := by
  constructor
  · intro ok
    refine ⟨0,Nat.zero_le _,s,?_⟩
    cases v with
    | flag => cases fuel <;> simp [verdict] at ok <;> cases ok.1 <;> cases ok.2 <;> rfl
    | _ => cases fuel <;> cases ok
  · rintro ⟨iters,_,_,ok⟩
    cases iters with
    | zero =>
      cases Option.some.inj ok
      cases fuel <;> rfl
    | succ => cases ok

theorem boundedRun (checked : Checked p fs) (safe : Safe fs m.project) :
    verdict p fuel m = some (ticks,answer) ↔
    ∃ iters ≤ fuel, ∃ finals, run p iters m = some (.returned ticks (.flag answer) finals) := by
  induction fuel generalizing m with
  | zero =>
    cases m with
    | active => simp [verdict,Storage.Memory.Events.run]
    | returned => exact stopped _ _ _ _
  | succ fuel ih =>
    cases m with
    | returned => exact stopped _ _ _ _
    | active n frames =>
      simp only [verdict,Option.bind_eq_bind,Option.bind_eq_some_iff]
      constructor
      · rintro ⟨mid,go,done⟩
        obtain ⟨advanced,typed⟩ := move checked safe go
        obtain ⟨iters,fit,finals,ran⟩ := (ih typed).mp done
        exact ⟨iters+1,Nat.succ_le_succ fit,finals,by rw [Storage.Memory.Events.run,advanced]; exact ran⟩
      · rintro ⟨iters,fit,finals,ran⟩
        cases iters with
        | zero => cases ran
        | succ iters =>
          obtain ⟨mid,go,done⟩ := Option.bind_eq_some_iff.mp ran
          have hit := (step p safe).trans go
          exact ⟨mid,hit,(ih (move checked safe hit).2).mpr
            ⟨iters,Nat.le_of_succ_le_succ fit,finals,done⟩⟩

theorem result (checked : Checked p fs) (safe : ReadyAt fs x) :
    verdict p fuel (flip x).read = some (ticks,answer) ↔
    ∃ iters ≤ fuel, ∃ h s, Path primitive p iters x ⟨h,.returned ticks (.flag answer) s⟩ := by
  rw [boundedRun checked safe]
  constructor
  · rintro ⟨iters,fit,_,run⟩
    obtain ⟨h,s,path,_⟩ := returns.mp run
    exact ⟨iters,fit,h,s,(paths checked safe).mpr path⟩
  · rintro ⟨iters,fit,h,s,path⟩
    exact ⟨iters,fit,_,returns.mpr ⟨h,s,(paths checked safe).mp path,rfl⟩⟩

theorem initialSafe (h : Heap) (valid : f.valid fs = true)
    (sig : f.signature.params = Admission.signature) (made : Admission.Generated c w n) :
    ReadyAt fs (initial h f (params c w n)) := by
  rw [ReadyAt,entry]
  exact start valid sig made

theorem generated (h : Heap) (checked : Checked p fs) (valid : f.valid fs = true)
    (sig : f.signature.params = Admission.signature) (made : Admission.Generated c w n) :
    verdict p fuel (Storage.start f (params c w n)) = some (ticks,answer) ↔
    ∃ iters ≤ fuel, ∃ h' s, Path primitive p iters (initial h f (params c w n))
      ⟨h',.returned ticks (.flag answer) s⟩ := by
  rw [← entry h]
  exact result checked (initialSafe h valid sig made)

def covered (p : Program) (f : TypedFn) (calls : Calls) : Prop :=
  ∀ c w n, Admission.Generated c w n → calls c w n (.ok (.returned (.bool true))) →
    ∃ init iters ticks h s, Path primitive p iters (initial init f (params c w n))
      ⟨h,.returned ticks (.flag true) s⟩

theorem equivalent (checked : Checked p fs) (valid : f.valid fs = true)
    (sig : f.signature.params = Admission.signature) :
    covered p f calls ↔ Raw.covered p f calls := by
  rw [Raw.equivalent checked valid sig,← Storage.Memory.Events.equivalent]
  unfold covered Storage.Memory.Events.covered
  simp (config := {contextual := true}) only [show ∀ c w n, Admission.Generated c w n →
      ∀ init iters (last : World),
      Path primitive p iters (initial init f (params c w n)) last ↔
      Path evaluate p iters (initial init f (params c w n)) last from
    fun _ _ _ made init _ _ => paths checked (initialSafe init valid sig made)]

run_cmd do
  checkNativeProofAxioms ``boundedRun
  checkNativeProofAxioms ``result
  checkNativeProofAxioms ``generated
  checkNativeProofAxioms ``equivalent

end NativeProof.Frames.Raw.Events
