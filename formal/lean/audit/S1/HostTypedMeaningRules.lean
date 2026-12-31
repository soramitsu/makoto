import HostTypedMeaningCalls

/-! Transfer each regenerated obligation, with every hypothesis checked
    under the same assumptions as the conclusion. No new hypothesis is
    inserted in the proposition. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Transfer
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def rules (g : Obligation) : Rules :=
  (if caller g then [(lower,total buf pos)] else []) ++
  (if body g then [(nonzero,total updated (dec idx))] else []) ++
  (((g.binders.map Var.id).filter (predecessor g)).map fun i => (recurse,total (v 7 slice) (v i size)))

def check (g : Obligation) :=
  let pass := review (rules g) 512 g.hyps
  pass g.claim && g.hyps.all pass

variable {p : Program} {m : Meaning} {ρ : Valuation} {g : Obligation}

theorem ready (defs : workspace p = true) (law : Follows p m)
    (typed : Typed p ρ g) (hs : Given p ρ g.hyps) :
    Ready p m ρ (rules g) := by
  intro c u mem active
  simp only [rules,List.mem_append] at mem
  rcases mem with (first | own) | call
  · split at first <;> try contradiction
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp first)
    exact originalCall defs law (by assumption) typed hs
  · split at own <;> try contradiction
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp own)
    exact specCall defs law (by assumption) typed hs active
  obtain ⟨i,inside,eq⟩ := List.mem_map.mp call
  obtain ⟨_,ok⟩ := List.mem_filter.mp inside
  cases eq
  exact recursiveCall defs law ok typed hs active

theorem transfer (defs : workspace p = true) (law : Follows p m) (ok : check g = true)
    (proof : @Obligation.Valid m p g) : @Obligation.Valid (guarded p) p g := by
  intro ρ typed hs
  have usable := ready defs law (ρ := ρ) (g := g) typed hs
  obtain ⟨claim,context⟩ := Bool.and_eq_true_iff.mp ok
  unfold Term.holds
  rw [← checked defs law usable claim hs]
  exact proof ρ typed fun h inside => by
    unfold Term.holds
    rw [checked defs law usable (List.all_eq_true.mp context h inside) hs]
    exact hs h inside

theorem exampleTransfer {a : Term} (defs : workspace p = true) (law : Follows p m)
    (ok : review [] 512 [] a = true) (proof : ∀ ρ, @Term.holds m p a ρ) :
    ∀ ρ, @Term.holds (guarded p) p a ρ := by
  intro ρ
  unfold Term.holds
  rw [← checked defs law (ρ := ρ) (rules := []) (by simp [Ready]) ok (by simp [Given])]
  exact proof ρ

#print axioms ready
#print axioms transfer
#print axioms exampleTransfer
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Transfer
