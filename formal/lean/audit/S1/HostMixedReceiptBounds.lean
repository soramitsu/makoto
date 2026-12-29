import HostMixedReceiptProjection

/-! The interval checker needs a small set of atomic premises at the
    variables of the conclusion. Select those from positive conjunctions.
    The selection is only a search strategy. Omitting a useful fact can
    leave a receipt open, and including a fact requires it to be true. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Intervals

def pieces : Term → List Term
  | .bin .and a b => pieces a ++ pieces b
  | t => [t]

theorem implied [Meaning] {p : Schema.Program} {ρ : Valuation} {t : Term}
    (yes : t.holds p ρ) : ∀ h ∈ pieces t, h.holds p ρ := by
  induction t <;> try (intro h m; cases List.mem_singleton.mp m; exact yes)
  case bin op a b ha hb =>
    cases op <;> try (intro h m; cases List.mem_singleton.mp m; exact yes)
    rw [Term.holdsAnd] at yes
    intro h mem
    rcases List.mem_append.mp mem with left | right
    · exact ha yes.1 h left
    exact hb yes.2 h right

def split (g : Obligation) : Obligation := {g with hyps := g.hyps.flatMap pieces}

theorem combined [Meaning] {p : Schema.Program} {g : Obligation}
    (yes : (split g).Valid p) : g.Valid p := by
  intro ρ bound original
  refine yes ρ bound ?_
  intro h mem
  obtain ⟨t,inside,hit⟩ := List.mem_flatMap.mp mem
  exact implied (original t inside) h hit

def mentions (v : Raw.Full.Goal.Name) : Term → Bool
  | .var n => decide (n = v)
  | .bin _ a b => mentions v a || mentions v b
  | .not a | .neg a | .test _ a => mentions v a
  | _ => false

def useful (claim : Term) : Term → Bool
  | .bin .eq (.var x) _ | .bin .le (.var x) _ => mentions x claim
  | .bin .eq _ (.var y) | .bin .le _ (.var y) => mentions y claim
  | _ => false

def restrict (g : Obligation) : Obligation :=
  { g with hyps := (g.hyps.filter (useful g.claim)).take 8 }

theorem retained [Meaning] {p : Schema.Program} {g : Obligation}
    (yes : (restrict g).Valid p) : g.Valid p :=
  fun ρ bound original => yes ρ bound fun t mem =>
    original t (List.mem_filter.mp (List.mem_of_mem_take mem)).1

def project (bounds signs : Bool) (g : Obligation) : Option Obligation :=
  if bounds then (Lengths.convert signs (split g)).map restrict
  else Lengths.convert signs g

theorem projected [Meaning] {p : Schema.Program} {g h : Obligation} {bounds signs : Bool}
    (made : project bounds signs g = some h) (yes : h.Valid p) : g.Valid p := by
  cases bounds
  · exact Lengths.valid (by simpa [project] using made : Lengths.convert signs g = some h) yes
  simp only [project,ite_true] at made
  obtain ⟨_,converted,rfl⟩ := Option.map_eq_some_iff.mp made
  exact combined (Lengths.valid converted (retained yes))

end Receipts.Intervals

#print axioms Receipts.Intervals.implied
#print axioms Receipts.Intervals.combined
#print axioms Receipts.Intervals.retained
#print axioms Receipts.Intervals.projected
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
