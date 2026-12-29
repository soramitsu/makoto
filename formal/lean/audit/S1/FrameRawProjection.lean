import FrameSlotEquivalence
import FrameRawLimit

/-! On a checked program, finite runs of the raw evaluator and the
    indexed evaluator agree exactly on any Boolean verdict and counter.
    The theorem also relates incomplete runs. -/

namespace NativeProof.Frames.Raw
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

open RuntimeMachine RuntimeRefinement HostMatrixSource

def outcome : Nat × Value × Slots → Option (Nat × Bool)
  | (ticks,.flag b,_) => some (ticks,b)
  | _ => none

variable {p : Program} {fs : Signatures} {f : TypedFn} {x y : Storage.Machine}
    {fuel ticks id aid pid gid n : Nat} {c w : List Nat} {answer : Bool} {calls : Calls}
    {rows : List (List Coeff)} {ws : List Weight}

theorem execution (checked : Checked p fs) (safe : Safe fs x.project) :
    verdict p fuel x = (Cursor.execute p fuel x.project).bind outcome := by
  induction fuel generalizing x with
  | zero =>
    cases x with
    | active => rfl
    | returned _ v => cases v <;> rfl
  | succ fuel ih =>
    cases x with
    | returned _ v => cases v <;> rfl
    | active n frames =>
      rw [verdict,Storage.Machine.project,Cursor.execute]
      have nextView := Storage.stepView p (.active n frames)
      rw [← step p safe] at nextView
      rw [Storage.Machine.project] at nextView
      rw [← nextView]
      cases advanced : next p (.active n frames) with
      | none => rfl
      | some z => exact ih (move checked safe advanced).2

theorem independent (checked : Checked p fs) (safe : Safe fs x.project)
    (same : x.project = y.project) : verdict p fuel x = verdict p fuel y := by
  have other := safe
  rw [same] at other
  rw [execution checked safe,execution checked other,same]

theorem exactVerdict (checked : Checked p fs) (safe : Safe fs x.project) :
    verdict p fuel x = some (ticks,answer) ↔
    ∃ finals, Cursor.execute p fuel x.project = some (ticks,.flag answer,finals) := by
  rw [execution checked safe,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨m,v,t⟩,done,result⟩
    cases v with
    | flag =>
      cases Option.some.inj result
      exact ⟨_,done⟩
    | _ => cases result
  · rintro ⟨t,done⟩
    exact ⟨_,done,rfl⟩

theorem generate (checked : Checked p fs) (valid : f.valid fs = true)
    (sig : f.signature.params = Admission.signature) (input : Admission.Generated c w n) :
    verdict p fuel (Storage.start f (params c w n)) = some (ticks,answer) ↔
    ∃ finals, Cursor.execute p fuel (Cursor.start f (params c w n)) =
      some (ticks,.flag answer,finals) := by
  rw [exactVerdict checked (start valid sig input),Storage.initial]

theorem observedReport (checked : Checked p fs) (target : p id = some f)
    (sig : f.signature.params = Admission.signature)
    (entry : erased p id = some (Matrix.compiled aid pid gid))
    (made : build rows ws = .invoke c w n)
    (hit : verdict p fuel (Storage.start f (params c w n)) = some (ticks,answer)) :
    RuntimeVerdict.defaultCheck p id rows ws = some answer ∧
    ∃ r, invoke p (2*maxSteps+1) maxDepth maxSteps id (params c w n) none = some r ∧
      r.verdict = answer ∧ r.steps = ticks := by
  obtain ⟨_,ran⟩ := (generate checked (checked _ _ target).2 sig ⟨_,_,made⟩).mp hit
  have fits : (params c w n).length ≤ f.locals.length := by
    rw [Admission.locals target entry]
    exact Nat.le_of_ble_eq_true rfl
  obtain ⟨r,done,yes,count⟩ := Cursor.report target fits (Admission.admit made sig) ran
  refine ⟨?_,r,done,yes,count⟩
  rw [RuntimeVerdict.defaultCheck,RuntimeVerdict.check,made]
  exact Option.map_eq_some_iff.mpr ⟨_,done,yes⟩

theorem histories (checked : Checked p fs) (valid : f.valid fs = true)
    (sig : f.signature.params = Admission.signature) :
    covered p f calls ↔ Cursor.agrees p f calls :=
  (equivalent checked valid sig).trans Storage.equivalence

run_cmd do
  checkNativeProofAxioms ``execution
  checkNativeProofAxioms ``independent
  checkNativeProofAxioms ``generate
  checkNativeProofAxioms ``observedReport
  checkNativeProofAxioms ``histories

end NativeProof.Frames.Raw
