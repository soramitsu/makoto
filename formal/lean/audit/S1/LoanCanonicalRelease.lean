import LoanCanonicalData
import LoanCanonicalPaths
import LoanNestedPackage

/-! The projected byte stream, decoded code, statements and contracts
are for the counter with a grouped dispatch and a tested choice. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.Release
open Control Steps
open Lengths.SourceValues (Octet)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

open Contracts

def loop12 : LoopSpec := ⟨12,conservation,.localVar 0⟩

theorem declared_count : specification actual 9 = some (mainSpec [Contracts.outer,loop12]) := by core_refl
theorem declared_step : specification actual 10 = some helper := by core_refl

theorem entry_guard (p r : Steps.Input) {n k i : Int} (h : Header n k i)
    (yes : decide (k > 0) = true) (s : Frame) (o : Choice) :
    Satisfied (argument k r.value) none helper.pre ∧
    ∃ t, invoke actual o.val (retained s k r.value) .step = some t ∧
      Ensured actual 10 (argument k r.value)
        (fun v u => v = some (.num .u8 (k-1)) ∧ u 1 = some r.write.value) (t 5) t :=
  helper_safe linked declared_step s r o k (guard_true proof20 p r h yes) h.left.2

theorem returns_value {p : Schema.Program}
    (read : Windows.CoreBytes.Projected bytes Schema.decode p)
    (accept : Live) {n : Nat} (fit : n ≤ 255) (r : Steps.Input) (o : Nat → Choice) :
    Good p 9 16 (argument n r.value)
      (Ensured p 9 (argument n r.value) (contract n r.write.value)) o := by
  have count : specification p 9 = some (mainSpec [Contracts.outer,loop12]) := by
    cases projected.unique read
    exact declared_count
  exact count_ensured count
    (Canonical.substitution projected linked layout (Nat.le_refl _) parsed
      (rules accept) fit r o p read)

/-- This execution theorem has no dependency on the two contradictory
path premises, the earlier counter proof, or its scalar inventory. -/
theorem runs {p : Schema.Program} (read : Windows.CoreBytes.Projected bytes Schema.decode p)
    {n : Nat} (fit : n ≤ 255) (r : Steps.Input) (o : Nat → Choice) :
    Good p 9 16 (argument n r.value)
      (Ensured p 9 (argument n r.value) (contract n r.write.value)) o :=
  returns_value read live fit r o

structure Result (p : Schema.Program) : Prop where
  obligations : borrower ∧ scalar
  loans : Sequence.Entire (Sequence.Demo.atIndex 1)
  services : Interface p
  flags : Structured.layout p 9 = some (extent 3)
  body : decode p 9 16 = some (counter fragment)
  count_spec : specification p 9 = some (mainSpec [Contracts.outer,loop12])
  step_spec : specification p 10 = some helper
  step : StepsSafe p
  count : ∀ {n : Nat}, n ≤ 255 → ∀ (r : Steps.Input) (o : Nat → Choice),
    Good p 9 16 (argument n r.value)
      (Ensured p 9 (argument n r.value) (contract n r.write.value)) o

theorem release {p : Schema.Program}
    (read : Windows.CoreBytes.Projected bytes Schema.decode p) : Result p := by
  cases projected.unique read
  exact ⟨inventory,Lengths.Use.viaObligations inventory.1,linked,layout,parsed,
    declared_count,declared_step,helper_safe linked declared_step,
    fun fit r o => runs projected fit r o⟩

theorem actual_result : Result actual := release projected

#print axioms declared_count
#print axioms declared_step
#print axioms entry_guard
#print axioms runs
#print axioms release
#print axioms actual_result
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.Release
