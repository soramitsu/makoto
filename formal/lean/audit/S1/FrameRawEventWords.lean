import FrameRawEventHistory
import FrameRawProjection

/-! Word bounds about the ABI suffice for the initial typing
    invariant. A call need not come from any matrix, even when its
    arguments are malformed as a contradiction request. -/

namespace NativeProof.Frames.Raw.Events
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
open Storage.Memory Storage.Memory.Events
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

open RuntimeMachine RuntimeRefinement

def Words (c w : List Nat) (n : Nat) : Prop :=
  (∀ x ∈ c, x < 2^64) ∧ (∀ x ∈ w, x < 2^64) ∧ n < 2^64

variable {p : Program} {fs : Signatures} {f : TypedFn} {id iters fuel ticks n : Nat}
    {answer : Bool} {c w : List Nat} {h h' : Heap} {s : File} {calls : Calls}

theorem words (input : Admission.Generated c w n) : Words c w n := by
  obtain ⟨_,_,made⟩ := input
  exact Admission.fits made

theorem ready (valid : f.valid fs = true) (sig : f.signature.params = Admission.signature)
    (ok : Words c w n) : Safe fs (Storage.start f (params c w n)).project := by
  rw [Storage.initial]
  apply first valid
  rw [sig]
  exact ⟨ok.1,ok.2.1,⟨rfl,.inl ⟨rfl,ok.2.2⟩⟩,True.intro⟩

theorem wordResult (h : Heap) (checked : Checked p fs) (valid : f.valid fs = true)
    (sig : f.signature.params = Admission.signature) (ok : Words c w n) :
    verdict p fuel (Storage.start f (params c w n)) = some (ticks,answer) ↔
    ∃ iters ≤ fuel, ∃ h' s, Path primitive p iters (initial h f (params c w n))
      ⟨h',.returned ticks (.flag answer) s⟩ := by
  rw [← entry h]
  exact result checked (by rw [ReadyAt,entry]; exact ready valid sig ok)

theorem report (checked : Checked p fs) (target : p id = some f)
    (sig : f.signature.params = Admission.signature) (ok : Words c w n)
    (ran : Path primitive p iters (initial h f (params c w n))
      ⟨h',.returned ticks (.flag answer) s⟩) :
    ∃ r, invoke p (2*maxSteps+1) maxDepth maxSteps id (params c w n) none = some r ∧
      r.verdict = answer ∧ r.steps = ticks := by
  have valid := (checked _ _ target).2
  have fits : (params c w n).length ≤ f.locals.length := by
    have len := congrArg List.length (layout valid)
    simp [sig,Admission.signature] at len
    simp [params]
    omega
  have admitArgs : admitted f (params c w n) = true := by
    simp [admitted,sig,params,Admission.signature,RuntimeEval.hasType]
    exact ⟨ok.1,ok.2.1,rfl,.inl ⟨rfl,ok.2.2⟩⟩
  have raw := (wordResult h checked valid sig ok).mpr ⟨iters,Nat.le_refl _,h',s,ran⟩
  obtain ⟨_,executed⟩ := (exactVerdict checked (ready valid sig ok)).mp raw
  rw [Storage.initial] at executed
  exact Cursor.report target fits admitArgs executed

def Observations (p : Program) (f : TypedFn) (calls : Calls) : Prop :=
  ∀ c w n, calls c w n (.ok (.returned (.bool true))) →
    Words c w n ∧ ∃ init iters ticks h s, Path primitive p iters (initial init f (params c w n))
      ⟨h,.returned ticks (.flag true) s⟩

theorem refines (checked : Checked p fs) (target : p id = some f)
    (sig : f.signature.params = Admission.signature) (observed : Observations p f calls) :
    Refines p id calls := by
  intro c w n yes
  obtain ⟨shape,_,_,_,_,_,done⟩ := observed _ _ _ yes
  obtain ⟨r,ran,answer,_⟩ := report checked target sig shape done
  exact ⟨_,_,_,r,ran,answer⟩

theorem restricted : Observations p f (Admission.trim calls) ↔ covered p f calls := by
  constructor
  · intro observed c w n made yes
    exact (observed c w n ⟨made,yes⟩).2
  · intro accepted c w n yes
    exact ⟨words yes.1,accepted c w n yes.1 yes.2⟩

run_cmd do
  checkNativeProofAxioms ``wordResult
  checkNativeProofAxioms ``report
  checkNativeProofAxioms ``refines
  checkNativeProofAxioms ``restricted

end NativeProof.Frames.Raw.Events
