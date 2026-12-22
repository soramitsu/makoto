import RemainingEffectCompletion

/-! Bounds from the actual operand programs and the size tests in
the extension decoders. The two computed local families have separate
checks on the corresponding finite selector fields. -/
namespace NiuePay.RemainingRanges
open RemainingEffect OperandCorpus OperandMachine OperandSites
open ExecutionOperands ExecutionOperands.Fixed

set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option autoImplicit false
noncomputable section

def sizeField (r : Registers) := (slice field1 r.word.toNat).toNat

def permitted (r : Registers) (minField : Nat) := minField ≤ sizeField r

theorem width (r : Registers) : 8 * 2^(sizeField r) ∈ InnerEffects.sizes := by
  have h : sizeField r < 4 := (slice field1 r.word.toNat).isLt
  have b : sizeField r = 0 ∨ sizeField r = 1 ∨ sizeField r = 2 ∨ sizeField r = 3 := by omega
  rcases b with q | q | q | q <;> rw [q] <;> decide

theorem extension (r : Registers) (m w : Nat) (eq : m = 2 ∧ w = 16 ∨ m = 3 ∧ w = 32)
    (ok : permitted r m) : 0 < w ∧ w ≤ 8 * 2^(sizeField r) := by
  have h : sizeField r < 4 := (slice field1 r.word.toNat).isLt
  unfold permitted at ok
  have b : sizeField r = 2 ∨ sizeField r = 3 := by omega
  rcases b with q | q <;> rw [q] <;> simp only [show 8 * 2^(2:Nat) = (32:Nat) by rfl,show 8 * 2^(3:Nat) = (64:Nat) by rfl] <;> omega

structure Ticket where
  number : Fin 4817
  mode : Mode
  minimum : Nat
  program : Program
  same : (Site.mk false number).program = program

def Safe (t : Ticket) : Prop :=
  ∀ (r : Registers) (_ : permitted r t.minimum) (a : Args)
    (h : admissible (context OperandEntry.sail false r) t.program),
    invoke (context OperandEntry.sail false r) t.program h false = some a →
    valid a t.mode

theorem domain (s : Site) (r : Registers) (t : Ticket)
    (safe : Safe t) (guard : permitted r t.minimum) (same : s.program = t.program)
    (ok : atCall s r) (args : Args)
    (outputs : ∀ c, evaluate s r ok c = some (.invoke args)) :
    valid args t.mode := by
  have h := outputs false
  unfold evaluate at h
  split at h
  · rename_i yes
    have n := ok (Option.some.inj ((gate s r false).symm.trans yes))
    have lhs := n.lhs
    let p := context OperandEntry.sail false r
    change Option.map Effect.invoke (invoke p s.program lhs false) = some (.invoke args) at h
    have invokeEq : invoke p s.program lhs false = some args := by
      cases q : invoke p s.program lhs false <;> simp [q] at h
      rw [h]
    unfold Safe at safe
    rw [← same] at safe
    exact safe r guard args lhs invokeEq
  · split at h <;> cases h

#print axioms width
#print axioms extension
#print axioms domain
end
end NiuePay.RemainingRanges
