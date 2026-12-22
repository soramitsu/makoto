import LoanNestedPost

/-! The execution, logical borrower result, helper contract and
annotation facts all refer to one decoded Core. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Contracts
open Makoto.S1.Bridge.LoanGoals.LoanWeights.Sparse
open Makoto.S1.Bridge.LoanGoals.LoanWeights (run17 run18 run19 run20 run21 run22 run23 run24 run25 run26 run27)
open Sequence.Certificates Sequence.Certificates.Link.Combined.Second
open Makoto.S1.CoreVC.Native
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 40000000

def StepsSafe (p : Schema.Program) :=
  ∀ (s : Frame) (r : Steps.Input) (o : Choice) (k : Int), 0 < k → k ≤ 255 →
    Satisfied (argument k r.value) none helper.pre ∧
    let saved := retained s k r.value
    ∃ t, invoke p o.val saved .step = some t ∧
      Ensured p 10 (argument k r.value)
        (fun v u => v = some (.num .u8 (k-1)) ∧ u 1 = some r.write.value) (t 5) t

theorem helper_safe {p : Schema.Program} (link : Interface p)
    (spec : specification p 10 = some helper) : StepsSafe p := by
  intro s r o k pos fit
  have pre : Satisfied (argument k r.value) none helper.pre := by
    simp [Satisfied,helper,CoreVC.eval,Bridge.compute,scalarState,number,Value.num,argument,
      bindArray,setSlot,pos]
  exact ⟨pre,step_post link spec s r o ⟨by omega,fit⟩ pre⟩

theorem helper_at_guard (p r : Steps.Input) {n k i : Int} (h : Steps.Header n k i)
    (taken : decide (k > 0) = true) (s : Frame) (o : Choice) :
    Satisfied (argument k r.value) none helper.pre ∧
    ∃ t, invoke program o.val (retained s k r.value) .step = some t ∧
      Ensured program 10 (argument k r.value)
        (fun v u => v = some (.num .u8 (k-1)) ∧ u 1 = some r.write.value) (t 5) t :=
  helper_safe linked_services step_spec s r o k (Steps.guard_true valid20 p r h taken) h.left.2

structure Checked (p : Schema.Program) : Prop where
  receipts : Bound16
  calls : ArithmeticChecks
  original : actualInventory ∧ NestedReceipt.suffix
  loans : Sequence.Entire (Sequence.Demo.atIndex 1)
  graph : Interface p
  count : specification p 9 = some (mainSpec [outer,nestedLoop])
  step : specification p 10 = some helper
  step_inputs : StepsSafe p
  guarded : ∀ (_q r : Steps.Input) {n k i : Int}, Steps.Header n k i →
    decide (k > 0) = true → ∀ (s : Frame) (o : Choice),
    Satisfied (argument k r.value) none helper.pre ∧
    ∃ t, invoke p o.val (retained s k r.value) .step = some t ∧
      Ensured p 10 (argument k r.value)
        (fun v u => v = some (.num .u8 (k-1)) ∧ u 1 = some r.write.value) (t 5) t
  iterations : ∀ {n k i : Int} {s t : Frame} {r u : Steps.Input},
    Steps.Header n k i → Steps.Ready n k i r s →
    Steps.Advance n k i → Steps.Ready n (k-1) (i+1) u t →
    At outer s k ∧ At outer t (k-1) ∧ k-1 < k
  count_inputs : ∀ {n : Nat}, n ≤ 255 → ∀ (r : Steps.Input) (o : Nat → Choice),
    Good p 9 13 (argument n r.value)
      (Ensured p 9 (argument n r.value) (contract n r.write.value)) o

theorem all_inputs {p : Schema.Program}
    (read : Windows.CoreBytes.Projected (Identity.pack dataCore) Schema.decode p) : Checked p := by
  cases same_core.unique read
  exact ⟨bound,⟨run17,run18,run19,run20,run21,run22,run23,run24,run25,run26,run27⟩,
    ⟨bound.accepted,exact_suffix⟩,Lengths.Use.viaObligations bound.obligations,linked_services,
    count_spec,step_spec,helper_safe linked_services step_spec,helper_at_guard,back_edge,
    fun fit r o => nested_post same_core fit r o⟩

theorem plain_steps : StepsSafe merged := helper_safe Structured.original plain_step_spec

#print axioms helper_safe
#print axioms helper_at_guard
#print axioms all_inputs
#print axioms plain_steps
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Contracts
