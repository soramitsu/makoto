import LoanLoopsReceiptIndex

/-! Associate each reached head with the original site and its ordered
receipt positions. An outer rank is also an actual scalar operand for
the helper. Every scheduled return has a postcondition position. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

def HeadClaims (t : Index) (d : Entry) : Prop :=
  Covered t (one d.site "invariant_entry") ∧
    (d.slot = 4 → Covered t (one d.site "invariant_preserved") ∧
      Covered t (one d.site "termination"))

def Heads (t : Index) (p : Schema.Program) (r : Report) (body : Raw) : Prop :=
  ∀ n : Nat, n ≤ 255 → ∀ (a : Steps.Input) (o : Nat → Choice)
    (h : List Loop.Op) (j : Nat) (b : Code) (k : Stack) (s : Frame) (i : Nat),
    Control.Path (tick (machine p) o) (.enter (counter r.shape.term) [] (argument n a.value) 0)
      (.enter (.loop h j b) k s i) →
      ∃ d ∈ r.entries, d.slot = j ∧ Located d body ∧ HeadClaims t d ∧ AtLoop p o d h b k s i

/-- Project the helper's by-value argument from the caller at a loop head.
Only local zero is read by its scalar precondition. -/
def scalarArgument (s : Frame) : Frame := fun i => if i = 0 then s 2 else none

def Ranks (t : Index) (p : Schema.Program) (r : Report) (body : Raw) : Prop :=
  ∀ n : Nat, n ≤ 255 → ∀ (a : Steps.Input) (o : Nat → Choice) (rank : Nat), rank ≤ n →
    ∃ s i, Arrives p r.shape n a o rank s i ∧
      ∃ d ∈ r.entries, d.slot = 4 ∧ Located d body ∧ Contracts.At d.stated s rank ∧
        HeadClaims t d ∧
        (0 < rank → Covered t (one t.plan.call "precondition") ∧
          Satisfied (scalarArgument s) none Contracts.helper.pre ∧
          Covered t ⟨"step",t.plan.sub,"overflow",1⟩ ∧ 0 ≤ (rank : Int)-1 ∧ (rank : Int)-1 ≤ 255) ∧
        (rank = 0 → ∃ u, Contracts.At d.stated u 0 ∧
          tick (machine p) o (.enter (.loop Loop.code.head 4 (outerBody r.shape.term))
            [.block afterLoop] s i) = some (.unwind (proceed u (i+1)) [.block afterLoop]))

def Finished (t : Index) (p : Schema.Program) (r : Report) : Prop :=
  ∀ n : Nat, n ≤ 255 → ∀ a : Steps.Input, ∃ v s i,
    Covered t (one t.plan.done "postcondition") ∧ Infer.Outcome p n a v s ∧
    ∀ o, Control.Path (tick (machine p) o)
      (.enter (counter r.shape.term) [] (argument n a.value) 0)
      (.unwind ⟨.ret v,s,i⟩ [])

structure Execution (t : Index) (p : Schema.Program) (r : Report) : Prop where
  every : ∀ need ∈ t.plan.rows, Covered t need
  sites : ∃ f body, Source p r.shape r.entries f body ∧
    Heads t p r body ∧ Ranks t p r body
  step : Covered t ⟨"step",t.plan.stepDone,"postcondition",1⟩ ∧ StepsSafe p
  returns : Finished t p r

variable {label : String} {t : Index} {p : Schema.Program} {r : Report}

theorem head (linked : Indexed label t p r) (d : Entry) (atSite : d ∈ r.entries) :
    HeadClaims t d := by
  refine ⟨associated linked d atSite (by simp [checkpoint]),?_⟩
  intro outer
  exact ⟨associated linked d atSite (by simp [checkpoint,outer,restartAt]),
    associated linked d atSite (by simp [checkpoint,outer,restartAt])⟩

theorem ended (linked : Indexed label t p r) (sound : LoopCheck.Sound p r) : Finished t p r := by
  intro n fit a
  have result := sound.shape.2.2.2.2 n fit a
  obtain ⟨v,state,i,post,uniform⟩ := result.full.1.typed
  refine ⟨v,state.frame,i,extra linked (by simp [Plan.extra]),post,?_⟩
  intro o
  obtain ⟨f,ran⟩ := (uniform.execution o).eval
  have final := (ran f (Nat.le_refl _)).2
  simp only [execute,sound.shape.2.2.2.1.code,bind,Option.bind_some] at final
  exact Control.simulation [] final

theorem history (linked : Indexed label t p r) (sound : LoopCheck.Sound p r) :
    Execution t p r := by
  obtain ⟨f,body,source,observed,all⟩ := sound.assertions
  refine ⟨(total linked).2.2,⟨f,body,source,?_,?_⟩,
    ⟨extra linked (by simp [Plan.extra]),helper_safe sound.shape.2.1 sound.shape.2.2.2.1.step⟩,
      ended linked sound⟩
  · intro n fit a o h j b k s i path
    obtain ⟨d,mem,slot,found,_,_,_,atHead⟩ := observed n fit a o h j b k s i path
    exact ⟨d,mem,slot,found,head linked d mem,atHead⟩
  · intro n fit a o rank bound
    obtain ⟨s,i,reached,d,mem,slot,found,atHead,stopped⟩ := all n fit a o rank bound
    refine ⟨s,i,reached,d,mem,slot,found,atHead,head linked d mem,?_,stopped⟩
    intro positive
    refine ⟨extra linked (by simp [Plan.extra]),?_,extra linked (by simp [Plan.extra]),
      by omega,by omega⟩
    have number : Contracts.number (scalarArgument s 0) = some rank := reached.2
    simp [Satisfied,CoreVC.eval,Contracts.helper,scalarState,number,Bridge.compute,positive]

#print axioms ended
#print axioms history
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt
