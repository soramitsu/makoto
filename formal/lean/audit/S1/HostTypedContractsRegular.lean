import HostTypedContracts
import HostFlowDynamicAutomatic

/-! Lift checked regular bodies to both cooperative cursors. The regular gate
    is explicit. An empty list of residual jobs alone does not establish it. -/
namespace Makoto.S1.Cooperative.Network.Typed.Contracts
open Schema Raw Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {t : Packet} {bs : List UInt8}
    {ids : List Nat} {depth budget : Nat}

/-- The bytes identify one program. The function equations have a model, and
    every such model gives the typed driver contracts. -/
def Decoded (bs : List UInt8) (p : Schema.Program) : Prop :=
  (∀ q, Raw.Represents bs q ↔ q = p) ∧ (∃ m, Goal.Follows p m) ∧
  ∀ m, Goal.Follows p m → @Correct m p

theorem generated (ok : Generated.check bs = some (p,t,ids))
    (pass : Receipts.Regular.permits p = true) (goals : Generated.AllGoals p t) :
    ids = [] ∧ Decoded bs p := by
  obtain ⟨dec,gen,checks,left⟩ := Generated.accepted.mp ok
  refine ⟨?_,Raw.uniqueAt dec,(Generated.table gen checks).1,?_⟩
  · simpa only [Generated.remaining,pass,if_true,Option.some.injEq] using left.symm
  intro m eqs
  letI : Meaning := m
  exact Contracts.lift (Receipts.Regular.ofGoals pass gen checks eqs (goals m eqs)).1

theorem automatic (ok : Generated.Automatic.check bs depth budget = some (p,t,ids))
    (pass : Receipts.Regular.permits p = true) (goals : Generated.AllGoals p t) :
    ids = [] ∧ Decoded bs p := by
  obtain ⟨same,_,model,valid,_⟩ := Generated.Automatic.source ok
  have left := (Generated.Automatic.accepted.mp ok).2.2.2
  refine ⟨?_,same,model,?_⟩
  · simpa only [Generated.remaining,pass,if_true,Option.some.injEq] using left.symm
  intro m eqs
  letI : Meaning := m
  exact Contracts.lift (rawCorrect (Receipts.Regular.ready pass).1 (valid.mp goals m eqs))

/-- Successful receipt replay supplies the public goals and the regular gate. -/
theorem receipt {observer base : List UInt8} {profile : String} {rows : List (List UInt8)}
    {d : Document} {ls : List Ukehi.Line}
    (ok : Receipts.Regular.verify bs observer profile base rows = some (d,p,t,ls)) :
    Generated.AllGoals p t ∧ Decoded bs p := by
  have tab := (Receipts.Regular.checked ok).1
  refine ⟨?_,Raw.uniqueAt tab.decoded,tab.model,?_⟩
  · intro m eqs g mem
    letI : Meaning := m
    exact publicValid (tab.valid m eqs) mem
  intro m eqs
  letI : Meaning := m
  exact Contracts.lift ((Receipts.Regular.certified ok).2.2.1 m eqs)

#print axioms generated
#print axioms automatic
#print axioms receipt
end Makoto.S1.Cooperative.Network.Typed.Contracts
