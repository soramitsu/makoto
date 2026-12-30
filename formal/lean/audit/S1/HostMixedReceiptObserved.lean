import HostMixedReceiptFresh

/-! Arithmetic projection for integer observations. A later checker can
    use the same lemma with any collected table if it derives the typed
    observation facts directly from the original declarations. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Fields

def safe (n : Nat) (g : Obligation) : Bool :=
  (g.binders.all fun v => decide (v.id < n)) &&
    g.claim.low n && g.hyps.all (fun h => h.low n)

def replace (n : Nat) (xs : List Term) (g : Obligation) : Obligation :=
  {g with
    binders := g.binders ++ introduce n xs
    hyps := g.hyps.map (shadow n xs)
    claim := shadow n xs g.claim}

def peel (g : Obligation) : Obligation :=
  match g.claim with
  | .bin .imp a b => {g with hyps := g.hyps ++ [a], claim := b}
  | _ => g

variable [Meaning] {p : Schema.Program} {g : Obligation} {n : Nat} {xs : List Term}

theorem mapped (low : safe n g = true)
    (ready : ∀ ρ, Appropriate p ρ g.binders →
      ∀ t ∈ xs, Fit p false .MathInt (t.val p ρ) ∧ ¬t.holds p ρ)
    (yes : (replace n xs g).Valid p) : g.Valid p := by
  simp only [safe,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at low
  obtain ⟨⟨fresh,conclusion⟩,hyps⟩ := low
  intro ρ typed facts
  have vals : ∀ a ∈ xs, ¬a.holds p ρ := fun a i => (ready ρ typed a i).2
  unfold Term.holds
  rw [← same conclusion vals]
  apply yes (extend p ρ n xs) (extended typed fresh fun a i => (ready ρ typed a i).1)
  intro h mem
  obtain ⟨old,fromList,rfl⟩ := List.mem_map.mp mem
  unfold Term.holds
  rw [same (hyps old fromList) vals]
  exact facts old fromList

theorem restored (ok : (peel g).Valid p) : g.Valid p := by
  unfold peel at ok
  split at ok
  · rename_i a b hit
    intro ρ typed facts
    rw [hit,Term.holdsImp]
    intro assumed
    apply ok ρ typed
    intro h mem
    rcases List.mem_append.mp mem with original | later
    · exact facts h original
    cases List.mem_singleton.mp later
    exact assumed
  exact ok

end Receipts.Fields

#print axioms Receipts.Fields.mapped
#print axioms Receipts.Fields.restored
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
