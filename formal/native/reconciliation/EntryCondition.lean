import ConditionProof
import ExecutionWrites

/-! The outer conditional shared by the AArch32 guarded decoders.
For a true condition the inner decoder remains to be executed.
Failure skips the entire block, including all execution calls. -/
namespace NiuePay.EntryCondition
open Condition ExecutionWrites
set_option autoImplicit false

structure State where
  nzcv : Fin 16
  currentCond : Fin 16

def holds (s : State) : Bool := model s.nzcv s.currentCond

def testGate (s : State) (c : Bool) :=
  execute (if c then generated else sail) s.nzcv s.currentCond

theorem checked (s : State) (c : Bool) : testGate s c = some (holds s) := by
  cases c
  · exact Condition.source _ _
  · exact Condition.compiled _ _

variable {α : Type}

/-- Use none for a skipped block, keeping a failure to evaluate distinct. -/
def branch (s : State) (c : Bool) (body : Bool → α) : Option (Option α) := do
  let passed ← testGate s c
  if passed then return some (body c) else return none

theorem skip (s : State) (no : holds s = false) (body : Bool → α) (c : Bool) :
    branch s c body = some none := by simp [branch,checked,no]

theorem enter (s : State) (yes : holds s = true) (body : Bool → α) (c : Bool) :
    branch s c body = some (some (body c)) := by simp [branch,checked,yes]

theorem reduce (s : State) (body : Bool → α) :
    branch s true body = branch s false body ↔ (holds s = true → body true = body false) := by
  cases h : holds s <;> simp [branch,checked,h]

def setPassed (s : State) (f : Frame) : Frame := { f with passed := holds s }

theorem guarded_write (s : State) (f : Frame) (t : Trace) (guarded : t.gated = true) :
    (holds s = false ∧ ∀ c, observe (setPassed s f) c t = none) ∨
    (holds s = true ∧ ∃ j v, j < t.events.length ∧ ∀ c,
       observe (setPassed s f) c t = some (j,v)) := by
  cases h : holds s with
  | false =>
    left
    refine ⟨rfl,fun c => ?_⟩
    simp [observe,guard,guarded,setPassed,h]
  | true =>
    right
    exact ⟨rfl,terminal _ _ (by simp [setPassed,h])⟩

#print axioms checked
#print axioms skip
#print axioms enter
#print axioms reduce
#print axioms guarded_write
end NiuePay.EntryCondition
