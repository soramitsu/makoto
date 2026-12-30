import HostMixedReceiptCombined

/-! Retain an ordered slice of the comparison premises for a bounds
    claim. Follow the variables read by equations backwards through
    the premise list. The selection is only a hint. An entirely wrong
    selection still has to prove the original claim on fewer premises. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Operands

abbrev Names := List Raw.Full.Goal.Name

def dependencies : Term → Names
  | .var x => [x]
  | .bin _ a b => dependencies a ++ dependencies b
  | .not a | .neg a | .test _ a => dependencies a
  | _ => []

def previous (t : Term) (xs : Names) : Names :=
  match t with
  | .bin .eq (.var x) a =>
    if x ∈ xs then (dependencies a ++ xs).eraseDups else xs
  | _ => xs

def relevant (xs : Names) : Term → Bool
  | .bin .eq (.var x) _ => decide (x ∈ xs)
  | .bin .le (.int _) (.var x) | .bin .le (.var x) (.int _) =>
    decide (x ∈ xs)
  | _ => false

def choose (budget : Nat) (g : Obligation) : Obligation :=
  let needed := g.hyps.foldr previous (dependencies g.claim)
  {g with hyps := ((g.hyps.filter (relevant needed)).eraseDups).take budget}

theorem sufficient [Meaning] {p : Schema.Program} {g : Obligation} {budget : Nat}
    (yes : (choose budget g).Valid p) : g.Valid p := by
  intro ρ bound hyps
  refine yes ρ bound ?_
  intro h mem
  exact hyps _ (List.mem_filter.mp (List.mem_eraseDups.mp (List.mem_of_mem_take mem))).1

def projected (budget : Nat) (g : Obligation) : Option Obligation :=
  (Lengths.convert false (Intervals.split g)).map (choose budget)

theorem preserved [Meaning] {p : Schema.Program} {g h : Obligation} {budget : Nat}
    (made : projected budget g = some h) (yes : h.Valid p) : g.Valid p := by
  obtain ⟨b,converted,rfl⟩ := Option.map_eq_some_iff.mp made
  exact Intervals.combined (Lengths.valid converted (sufficient yes))

end Receipts.Operands

#print axioms Receipts.Operands.sufficient
#print axioms Receipts.Operands.preserved
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
