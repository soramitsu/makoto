import HostMixedReceiptBranchType

/-! For each selected conditional, its actual value and one of the
    two displayed cases hold together. Add this derived fact before
    abstracting that value. Compare native_proof/conditionals.rs. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Choice

def route : Term → Option Term
  | .bin .eq _ (.ite c a b) => some (.ite c a b)
  | _ => none

def fact : Term → Term
  | .ite c a b =>
    let x := Term.ite c a b
    .bin .or (.bin .and c (.bin .eq x a)) (.bin .and (.not c) (.bin .eq x b))
  | _ => .prop true

def choices (g : Obligation) := ((g.hyps ++ [g.claim]).filterMap route).eraseDups

def select (g : Obligation) (xs : List Term) : Obligation :=
  {g with hyps := g.hyps ++ xs.map fact}

def place (n count : Nat) (g : Obligation) : Obligation :=
  let tail := g.binders.drop n
  {g with binders := g.binders.take n ++ (tail.drop count ++ tail.take count)}

variable [Meaning] {p : Schema.Program} {g : Obligation} {xs : List Term}

theorem trueFact (ρ : Valuation) (t : Term) : (fact t).holds p ρ := by
  unfold fact
  split
  · rename_i c a b
    by_cases h : c.holds p ρ <;> simp [Term.valIte,h]
  simp

theorem selected (ok : (select g xs).Valid p) : g.Valid p := by
  intro ρ typed facts
  apply ok ρ typed
  intro h mem
  rcases List.mem_append.mp mem with prev | added
  · exact facts _ prev
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp added
  exact trueFact ρ a

theorem placed {n count : Nat} (ok : (place n count g).Valid p) : g.Valid p := by
  intro ρ typed facts
  apply ok ρ _ facts
  intro v inside
  apply typed
  simp only [place,List.mem_append] at inside
  have before : v ∈ g.binders.take n ++ g.binders.drop n := by
    rw [List.mem_append]
    rcases inside with mem | tail
    · exact .inl mem
    right
    have prior := List.mem_append.mpr (Or.symm tail)
    simpa only [List.take_append_drop] using prior
  simpa only [List.take_append_drop] using before

end Receipts.Choice

#print axioms Receipts.Choice.trueFact
#print axioms Receipts.Choice.selected
#print axioms Receipts.Choice.placed
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
