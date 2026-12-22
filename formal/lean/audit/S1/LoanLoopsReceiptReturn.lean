import LoanLoopsReceiptResolved
import LoanLoopsReceiptRules

/-! Obtain the result path from the statement-driven execution proof.
This route does not invoke the independent arithmetic derivation. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000


structure Returned (t : Index) (items : List Claim) (p : Schema.Program) (r : Report) : Prop where
  projected : CoreBytes.Projected (Identity.pack t.stream.input.core) Schema.decode p
  frames : Runs p r.shape
  exits : ∀ n : Nat, n ≤ 255 → ∀ a : Steps.Input, ∃ v s i,
    Resolved t items (one t.plan.done "postcondition") ∧ Infer.Outcome p n a v s ∧
    ∀ o, Control.Path (tick (machine p) o)
      (.enter (counter r.shape.term) [] (argument n a.value) 0)
      (.unwind ⟨.ret v,s,i⟩ [])

variable {p : Schema.Program} {r : Report} {t : Index} {label : String}

theorem backToCaller {items : List Claim} (all : Recorded t items)
    (idx : Indexed label t p r)
    (core : CoreBytes.Projected (Identity.pack t.stream.input.core) Schema.decode p)
    (accepted : Recognize.recognize p = some r.shape)
    (run : Runs p r.shape) : Returned t items p r := by
  refine ⟨core,run,?_⟩
  intro n fit a
  obtain ⟨v,state,i,post,uniform⟩ := (run n fit a).full.1.typed
  refine ⟨v,state.frame,i,resolved all (extra idx (by simp [Plan.extra])),post,?_⟩
  intro o
  obtain ⟨f,ran⟩ := (uniform.execution o).eval
  have final := (ran f (Nat.le_refl _)).2
  have test := ((Recognize.recognize_iff p r.shape).mp accepted).2.2.2
  simp only [execute,(Infer.exact_test.mp test).code,bind,Option.bind_some] at final
  exact Control.simulation [] final

theorem exit27 (all : Recorded t (borrower27 ++ scalar27)) (size : t.manifest.rows.length = 27)
    (idx : Indexed label t p r)
    (core : CoreBytes.Projected (Identity.pack t.stream.input.core) Schema.decode p)
    (accepted : Recognize.recognize p = some r.shape) :
    Returned t (borrower27 ++ scalar27) p r :=
  backToCaller all idx core accepted (replay27 accepted all size)

theorem exit29 (all : Recorded t (borrower29 ++ scalar29)) (size : t.manifest.rows.length = 29)
    (idx : Indexed label t p r)
    (core : CoreBytes.Projected (Identity.pack t.stream.input.core) Schema.decode p)
    (accepted : Recognize.recognize p = some r.shape) :
    Returned t (borrower29 ++ scalar29) p r :=
  backToCaller all idx core accepted (replay29 accepted all size)

#print axioms backToCaller
#print axioms exit27
#print axioms exit29
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt
