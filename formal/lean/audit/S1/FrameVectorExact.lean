import FrameVectorEnabled

/-! The address-carrying loop has exactly the observable results of
    the source-value driver. This includes failed lookups and exhausted
    resources. Successful calls agree on the Boolean and counter for
    every allocator, heap and choice of iteration budget. -/

namespace NativeProof.Frames.Vector
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
open Storage.Memory Storage.Memory.Events
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {p : Program} {fs : Signatures} {f : TypedFn} {x : World}
    {c w : List Nat} {n : Nat} {host : RuntimeRefinement.Calls}

def read (x : World) := (flip x).read

theorem projected (a : Allocator) (p : Program) (safe : Raw.Events.ReadyAt fs x) :
    Raw.next p (read x) = (next a p x).map read := by
  rw [Raw.step (x := read x) p safe]
  cases done : next a p x with
  | none =>
    cases hit : Storage.next p (read x) with
    | none => rfl
    | some m =>
      obtain ⟨_,step,_⟩ := Events.transition.mp hit
      obtain ⟨_,ran⟩ := enabled ((Raw.Events.pass safe).mpr step) a
      rw [done] at ran
      contradiction
  | some y =>
    exact Events.transition.mpr ⟨y,(Raw.Events.pass safe).mp (advanced done),rfl⟩

theorem exactRun (a : Allocator) (fuel : Nat) (checked : Raw.Checked p fs)
    (safe : Raw.Events.ReadyAt fs x) :
    run a p fuel x = Raw.verdict p fuel (read x) := by
  induction fuel generalizing x with
  | zero =>
    rcases x with ⟨_,st⟩
    cases st with
    | active => rfl
    | returned _ v => cases v <;> rfl
  | succ fuel ih =>
    rcases x with ⟨h,st⟩
    cases st with
    | returned _ v => cases v <;> rfl
    | active n frames =>
      have step := projected a p safe
      simp only [read,Events.flip,Events.state,World.read,Storage.Memory.State.read] at step ⊢
      rw [run,Raw.verdict,step]
      cases done : next a p ⟨h,.active n frames⟩ with
      | none => rfl
      | some y =>
        exact ih (Raw.Events.after checked safe ((Raw.Events.pass safe).mp (advanced done)))

theorem exactWords (a : Allocator) (h : Heap) (fuel : Nat)
    (checked : Raw.Checked p fs) (valid : f.valid fs = true)
    (sig : f.signature.params = Admission.signature) (ok : Raw.Events.Words c w n) :
    invokeWords a h p f fuel c w n =
      Raw.verdict p fuel (Storage.start f (params c w n)) := by
  rw [invokeWords,exactRun a fuel checked,read,entry]
  rw [Raw.Events.ReadyAt,entry]
  exact Raw.Events.ready valid sig ok

theorem independent (a b : Allocator) (h g : Heap) (fuel : Nat)
    (checked : Raw.Checked p fs) (valid : f.valid fs = true)
    (sig : f.signature.params = Admission.signature) (ok : Raw.Events.Words c w n) :
    invokeWords a h p f fuel c w n = invokeWords b g p f fuel c w n := by
  rw [exactWords _ _ _ checked valid sig ok,exactWords _ _ _ checked valid sig ok]

theorem compare (checked : Raw.Checked p fs) (valid : f.valid fs = true)
    (sig : f.signature.params = Admission.signature) (ok : Raw.Events.Words c w n) :
    compute p f c w n =
      Raw.verdict p Cursor.budget (Storage.start f (params c w n)) :=
  exactWords _ _ _ checked valid sig ok

theorem equivalent (checked : Raw.Checked p fs) (valid : f.valid fs = true)
    (sig : f.signature.params = Admission.signature) :
    agrees p f host ↔ Raw.Events.Observations p f host := by
  constructor
  · intro all c w n yes
    obtain ⟨ok,_,init,_,ticks,ran⟩ := all c w n yes
    obtain ⟨iters,_,_,_,done⟩ := path ran
    exact ⟨ok,init,iters,ticks,_,_,done⟩
  · intro all c w n yes
    obtain ⟨ok,init,iters,ticks,last,s,done⟩ := all c w n yes
    refine ⟨ok,available,init,iters,ticks,?_⟩
    rw [exactWords _ _ _ checked valid sig ok]
    exact (Raw.Events.wordResult init checked valid sig ok).mpr
      ⟨iters,Nat.le_refl _,last,s,done⟩

def tested (p : Program) (f : TypedFn) (host : RuntimeRefinement.Calls) : Prop :=
  ∀ c w n, Admission.Generated c w n → host c w n (.ok (.returned (.bool true))) →
    ∃ ticks, compute p f c w n = some (ticks,true)

theorem criterion (checked : Raw.Checked p fs) (valid : f.valid fs = true)
    (sig : f.signature.params = Admission.signature) :
    tested p f host ↔ Raw.covered p f host := by
  rw [Raw.bounded checked valid sig]
  constructor
  · intro all c w n made called
    obtain ⟨ticks,ok⟩ := all c w n made called
    exact ⟨ticks,(compare checked valid sig (Raw.Events.words made)).symm.trans ok⟩
  · intro all c w n made called
    obtain ⟨ticks,ok⟩ := all c w n made called
    exact ⟨ticks,(compare checked valid sig (Raw.Events.words made)).trans ok⟩

run_cmd do
  checkNativeProofAxioms ``criterion
  checkNativeProofAxioms ``projected
  checkNativeProofAxioms ``exactRun
  checkNativeProofAxioms ``exactWords
  checkNativeProofAxioms ``independent
  checkNativeProofAxioms ``compare
  checkNativeProofAxioms ``equivalent

end NativeProof.Frames.Vector
