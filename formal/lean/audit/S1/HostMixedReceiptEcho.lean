import HostMixedReceiptSorted
import EchoSelection
import EchoExamplePort
import EchoStatsRows
import HostSendProof

/-! Derive the matching Echo claim itself. Counter updates require
    the original refinement layout and a typed record. The sequence,
    parser and example checks use the program's specification model.
    A scheduler safety theorem is not an input. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Grounded

open HostReserve.VC.Package

variable {p : Schema.Program} {g : Obligation} [m : Meaning]

def stats (p : Schema.Program) (g : Obligation) : Bool :=
  decide (StatsRefinement.recognize p 2 = some EchoStats.layout) &&
    (EchoStats.closure ++ EchoStats.record ++ EchoStats.consumer).any (EchoStats.matchesRule g)

theorem statsChecked (ok : stats p g = true) : g.Valid p := by
  simp only [stats,EchoStats.matchesRule,WindowRows.applies,Bool.and_eq_true,List.any_eq_true,
    decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨layout,r,inside,⟨v,member,id,ty⟩,claim,premises⟩ := ok
  have proof : EchoStats.Valid r := by
    simp only [List.mem_append] at inside
    rcases inside with (a | b) | c
    · exact EchoStats.closureValid _ a
    · exact EchoStats.recordValid _ b
    exact EchoStats.consumerValid _ c
  intro ρ typed facts
  have fit := typed v member
  rw [Var.name,id,ty] at fit
  rw [← claim]
  exact proof p ρ layout fit fun h mem => facts _ (premises h mem)

def echo (p : Schema.Program) (g : Obligation) : Bool :=
  SendRows.accepts p SendRows.echo g || stats p g || EchoSelection.supports p g ||
    (EchoModel.check p && (decide (EchoRows.row g ∈ EchoRows.allRows) || EchoExamples.accepts p g.claim))

theorem echoChecked (eqs : Raw.Full.Goal.Follows p m) (ok : echo p g = true) : g.Valid p := by
  simp only [echo,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with ((send | counter) | selected) | ⟨model,choice⟩
  · exact SendRows.valid send
  · exact statsChecked counter
  · exact EchoSelection.sound eqs selected
  simp only [EchoModel.check,Bool.and_eq_true] at model
  obtain ⟨⟨_,dec⟩,port⟩ := model
  have exactModel : EchoModel.Exact m := fun xs h =>
    ⟨EchoDecimal.value eqs dec xs h,EchoPort.truth eqs dec port xs h⟩
  rcases choice with parse | literal
  · exact EchoRows.valid (EchoRows.complete _ parse) exactModel
  exact fun _ _ _ => EchoExamples.valid exactModel literal

end Receipts.Grounded

#print axioms Receipts.Grounded.statsChecked
#print axioms Receipts.Grounded.echoChecked
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
