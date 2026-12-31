import HostTypedMeaningTerms

/-! Transfer the original hypotheses and conclusion under the published
    carrier convention. A plain table follows its equations everywhere.
    The recursive cases use only the domains proved at each call. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Bounded
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def covers (p : Schema.Program) (r : Table) (g : Obligation) :=
  (ordinary g || restored p g) && scan p r g g.claim && g.hyps.all (scan p r g)

def question (p : Schema.Program) (r : Table) (g : Obligation) :=
  match r with
  | .acyclic => ordinary g
  | .total => ordinary g && Transfer.check g
  | .sum | .service => covers p r g

def empty (a : Term) : Obligation := ⟨none,.assertion,[],[],a⟩

def closed (p : Schema.Program) (r : Table) (a : Term) :=
  match r with
  | .acyclic => true
  | .total => Transfer.review [] 512 [] a
  | .sum | .service => scan p r (empty a) a

variable {p : Schema.Program} {m : Meaning} {g : Obligation} {r : Table} {a : Term}

theorem acyclic (ok : accepts p .acyclic = true) : Follows p (interpretation p .acyclic) := by
  have ready : grounded p id = true := (Bool.and_eq_true_iff.mp ok).1
  exact meaningFollows ready

theorem ordinaryValid (ok : ordinary g = true) (proof : @Obligation.Valid m p g) :
    Valid m p g := by
  intro ρ fit
  apply proof ρ
  intro x mem
  have value := fit x mem
  rwa [of_decide_eq_true (List.all_eq_true.mp ok x mem)] at value

theorem transported (defs : accepts p r = true) (law : Follows p m) (ok : covers p r g = true)
    (proof : @Obligation.Valid m p g) : Valid (interpretation p r) p g := by
  obtain ⟨prior,context⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨domain,checked⟩ := Bool.and_eq_true_iff.mp prior
  intro ρ typed hs
  have facts : Facts p (interpretation p r) g ρ := ⟨typed,hs⟩
  have env : Stable ρ ρ := fun _ _ => rfl
  unfold Term.holds
  rw [← unchanged defs law facts env checked]
  exact source proof domain law ρ typed fun h mem => by
    unfold Term.holds
    rw [unchanged defs law facts env (List.all_eq_true.mp context h mem)]
    exact hs h mem

theorem questionValid (defs : accepts p r = true) (ok : question p r g = true)
    (proof : ∀ m, Follows p m → @Obligation.Valid m p g) :
    Valid (interpretation p r) p g := by
  obtain ⟨m,law⟩ := existsModel defs
  cases r with
  | acyclic => exact ordinaryValid ok (proof _ (acyclic defs))
  | total =>
    obtain ⟨base,checked⟩ := Bool.and_eq_true_iff.mp ok
    exact ordinaryValid base (Transfer.transfer defs law checked (proof m law))
  | sum | service => exact transported defs law ok (proof m law)

theorem closedValid (defs : accepts p r = true) (ok : closed p r a = true)
    (proof : ∀ m, Follows p m → ∀ ρ, @Term.holds m p a ρ) :
    ∀ ρ, @Term.holds (interpretation p r) p a ρ := by
  obtain ⟨m,law⟩ := existsModel defs
  cases r with
  | acyclic => exact proof _ (acyclic defs)
  | total => exact Transfer.exampleTransfer defs law ok (proof m law)
  | sum | service =>
    intro ρ
    have facts : Facts p m (empty a) ρ := ⟨by simp [Typed,empty],by simp [empty]⟩
    unfold Term.holds
    rw [← unchanged defs law facts (σ := ρ) (fun _ _ => rfl) ok]
    exact proof m law ρ

#print axioms acyclic
#print axioms ordinaryValid
#print axioms transported
#print axioms questionValid
#print axioms closedValid
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Bounded
