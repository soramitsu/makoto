import FrameSlotHistory
import audit.NativeProof.MixedReceipt

/-! An accepting call on a signed matrix supplies the erased arithmetic
    replay needed by a scalar receipt. There is no choice of fuel in
    the hypothesis. A finite list of calls has a common sufficient
    replay budget, even when different branches take different paths. -/

namespace Makoto.S1.ScalarHost
open NativeProof RuntimeRefinement RuntimeTrace RuntimeMachine HostMatrixSource
open EvidenceReplay DirectAffineGoal
set_option autoImplicit false
set_option maxHeartbeats 1200000

structure Source (calls : Calls) where
  p : Program
  id : Nat
  aid : Nat
  pid : Nat
  gid : Nat
  f : TypeErasure.TypedFn
  target : p id = some f
  signature : f.signature.params = Frames.Admission.signature
  entry : erased p id = some (Matrix.compiled aid pid gid)
  adder : erased p aid = some Addition.compiled
  product : erased p pid = some (Product.compiled aid)
  cmp : erased p gid = some Comparison.compiled
  covered : Frames.Storage.covered p f calls

variable {calls : Calls}

def Source.kernel (s : Source calls) : Kernel :=
  ⟨erased s.p,s.id,s.aid,s.pid,s.gid,s.entry,s.adder,s.product,s.cmp⟩

theorem matrix (s : Source calls) {m : EvidenceReplay.Matrix} {ws : Weights}
    (yes : Host calls m ws (.ok true)) :
    ∃ needed, ∀ fuel, needed ≤ fuel → MixedReceipt.invoke s.kernel fuel m ws = true := by
  have checked := Frames.Storage.production s.target s.signature s.entry s.covered yes
  cases made : build m ws with
  | reject | limit => simp [RuntimeVerdict.defaultCheck,RuntimeVerdict.check,made] at checked
  | invoke cells weights cols =>
    simp only [RuntimeVerdict.defaultCheck,RuntimeVerdict.check,made,Option.map_eq_some_iff] at checked
    obtain ⟨report,computed,answer⟩ := checked
    obtain ⟨needed,ran⟩ := RuntimeMachine.invoke_sound _ _ _ _ _ _ _ _ computed answer
    refine ⟨needed,?_⟩
    intro fuel enough
    obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le enough
    have more := CoreExec.extend_observe _ _ extra _ _ _ _ ran
    simp only [MixedReceipt.invoke,made,decide_eq_true_eq]
    exact more

/-- Consume one accepting host call per branch and weight vector.
    A length mismatch at either end leaves no successful derivation. -/
inductive Batch (calls : Calls) : List EvidenceReplay.Matrix → List Weights → Prop where
  | nil : Batch calls [] []
  | cons {m : EvidenceReplay.Matrix} {ms : List EvidenceReplay.Matrix}
      {w : Weights} {ws : List Weights}
      (yes : Host calls m w (.ok true)) (tail : Batch calls ms ws) :
      Batch calls (m::ms) (w::ws)

variable {ms : List EvidenceReplay.Matrix} {ws : List Weights}

theorem aligned (h : Batch calls ms ws) : ms.length = ws.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem enough (s : Source calls) (h : Batch calls ms ws) :
    ∃ needed, ∀ fuel, needed ≤ fuel →
      (ms.zip ws).all (fun (m,w) => MixedReceipt.invoke s.kernel fuel m w) = true := by
  induction h with
  | nil => exact ⟨0,fun _ _ => rfl⟩
  | cons yes _ ih =>
    obtain ⟨first,head⟩ := matrix s yes
    obtain ⟨rest,tail⟩ := ih
    refine ⟨max first rest,?_⟩
    intro fuel big
    obtain ⟨fit,more⟩ := Nat.max_le.mp big
    simp [head fuel fit,tail fuel more]

theorem lengthMismatch (bad : ms.length ≠ ws.length) : ¬ Batch calls ms ws :=
  fun h => bad (aligned h)

theorem rejected {m : EvidenceReplay.Matrix} {w : Weights}
    (no : ¬ Host calls m w (.ok true)) : ¬ Batch calls (m::ms) (w::ws) := by
  intro h
  cases h with
  | cons yes _ => exact no yes

run_cmd do
  checkNativeProofAxioms ``matrix
  checkNativeProofAxioms ``enough

end Makoto.S1.ScalarHost
