import FrameVectorPass

/-! The address-carrying implementation is executable on its own.
    Every returned Boolean yields a path at precisely the measured
    counter and a typed interpreter report at the default limits.
    Neither the projection nor the typed interpreter is run here. -/

namespace NativeProof.Frames.Vector
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
open Storage.Memory Storage.Memory.Events
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open RuntimeRefinement RuntimeMachine

def run (a : Allocator) (p : Program) : Nat → World → Option (Nat × Bool)
  | _, ⟨_,.returned n (.flag b) _⟩ => some (n,b)
  | fuel+1, x@⟨_,.active _ _⟩ => do run a p fuel (← next a p x)
  | _, _ => none

def invokeWords (a : Allocator) (h : Heap) (p : Program) (f : TypedFn) (fuel : Nat)
    (c w : List Nat) (n : Nat) : Option (Nat × Bool) :=
  run a p fuel (initial h f (params c w n))

variable {a : Allocator} {p : Program} {x : World} {h : Heap}
    {f : TypedFn} {fs : Signatures} {n id fuel ticks : Nat}
    {c w : List Nat} {answer : Bool} {host : Calls}

theorem path (ran : run a p fuel x = some (ticks,answer)) :
    ∃ iters ≤ fuel, ∃ last s, Path Raw.Events.primitive p iters x
      ⟨last,.returned ticks (.flag answer) s⟩ := by
  induction fuel generalizing x with
  | zero =>
    rcases x with ⟨_,st⟩
    cases st with
    | active => cases ran
    | returned _ v =>
      cases v with
      | flag => cases Option.some.inj ran; exact ⟨0,Nat.le_refl _,_,_,.stop⟩
      | _ => cases ran
  | succ fuel ih =>
    rcases x with ⟨_,st⟩
    cases st with
    | active =>
      obtain ⟨_,step,later⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨iters,fit,_,_,done⟩ := ih later
      exact ⟨iters+1,Nat.succ_le_succ fit,_,_,.step (advanced step) done⟩
    | returned _ v =>
      cases v with
      | flag => cases Option.some.inj ran; exact ⟨0,Nat.zero_le _,_,_,.stop⟩
      | _ => cases ran

theorem verdict (checked : Raw.Checked p fs) (valid : f.valid fs = true)
    (sig : f.signature.params = Admission.signature)
    (ok : Raw.Events.Words c w n)
    (ran : invokeWords a h p f fuel c w n = some (ticks,answer)) :
    Raw.verdict p fuel (Storage.start f (params c w n)) = some (ticks,answer) :=
  (Raw.Events.wordResult h checked valid sig ok).mpr (path ran)

theorem report (checked : Raw.Checked p fs) (target : p id = some f)
    (sig : f.signature.params = Admission.signature)
    (ok : Raw.Events.Words c w n)
    (ran : invokeWords a h p f fuel c w n = some (ticks,answer)) :
    ∃ r, invoke p (2*maxSteps+1) maxDepth maxSteps id (params c w n) none = some r ∧
      r.verdict = answer ∧ r.steps = ticks := by
  obtain ⟨_,_,_,_,done⟩ := path ran
  exact Raw.Events.report checked target sig ok done

def agrees (p : Program) (f : TypedFn) (host : Calls) : Prop :=
  ∀ c w n, host c w n (.ok (.returned (.bool true))) →
    Raw.Events.Words c w n ∧ ∃ a h fuel ticks, invokeWords a h p f fuel c w n = some (ticks,true)

theorem refines (checked : Raw.Checked p fs) (target : p id = some f)
    (sig : f.signature.params = Admission.signature) (covered : agrees p f host) :
    Refines p id host := by
  intro c w n yes
  obtain ⟨shape,_,_,_,_,ran⟩ := covered c w n yes
  obtain ⟨r,result,answer,_⟩ := report checked target sig shape ran
  exact ⟨_,_,_,r,result,answer⟩

def base : Heap := ⟨fun _ => .flag false,fun _ => .flag false⟩

def compute (p : Program) (f : TypedFn) (c w : List Nat) (n : Nat) : Option (Nat × Bool) :=
  invokeWords available base p f Cursor.budget c w n

run_cmd do
  checkNativeProofAxioms ``path
  checkNativeProofAxioms ``verdict
  checkNativeProofAxioms ``report
  checkNativeProofAxioms ``refines

end NativeProof.Frames.Vector
