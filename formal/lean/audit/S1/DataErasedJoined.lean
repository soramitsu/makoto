import DataErasedArbitrary

/-! Proof-only facts and obligations. A conditional exports only
    implications whose hypotheses are the corresponding branch tests. -/
namespace Makoto.S1.Raw.Full.Goal.Erased
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

structure Added where
  facts : List Term
  goals : List Obligation

def Added.apply (d : Added) (σ : Sym) := {σ with facts := σ.facts ++ d.facts}

def Added.append (d e : Added) : Added := ⟨d.facts ++ e.facts,d.goals ++ e.goals⟩

def merge (test : Term) (yes no : Added) : List Term :=
  .bin .or test test.not :: (yes.facts.map test.imp ++ no.facts.map test.not.imp)

variable [Meaning] {p : Program} {ρ : Valuation}

theorem joined {test : Term} {yes no : Added}
    (left : test.holds p ρ → ∀ g ∈ yes.facts, g.holds p ρ)
    (right : test.not.holds p ρ → ∀ g ∈ no.facts, g.holds p ρ) :
    ∀ g ∈ merge test yes no, g.holds p ρ := by
  intro g mem
  rcases List.mem_cons.mp mem with rfl|more
  · rw [Term.holdsOr,Term.holdsNot]; exact Classical.em _
  rcases List.mem_append.mp more with first|second
  · obtain ⟨t,here,rfl⟩ := List.mem_map.mp first
    rw [Term.imp,Term.holdsImp]
    exact fun ht => left ht t here
  · obtain ⟨t,here,rfl⟩ := List.mem_map.mp second
    rw [Term.imp,Term.holdsImp]
    exact fun ht => right ht t here

#print axioms joined
end Makoto.S1.Raw.Full.Goal.Erased
