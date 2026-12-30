import HostTaskLocalFire

/-! Moving a pending local turn to the front preserves the full
    safety and progress test on all finite prefixes. There is no
    fairness hypothesis. The delayed thread may never be chosen. -/
namespace Makoto.S1.Tasks.Local
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {Q V F : Type} {i t j u : Nat} {v q w : Q} {r : Pool Q V}

variable [DecidableEq V] {m : Machine Q V F} {x y z : State Q V F}

theorem track (turn : m.dispatch v = .next q)
    (pair : Lag i t v q x y) (move : Step m x z) :
    ∃ out, Reachable m y out ∧ Lag i t v q z out := by
  cases pair with
  | same => exact ⟨_,.step .refl move,.same _⟩
  | @waiting s live bound =>
    cases move with
    | @schedule _ k tag a _ active fire =>
      by_cases diff : k = i
      · subst k
        rw [live] at active
        cases active
        rw [turn] at fire
        cases fire
        exact ⟨_,.refl,.same _⟩
      obtain ⟨out,hit,lag⟩ := other live bound diff fire q
      have keptSlot : (s.resume i t q).tasks.read k = some (.live tag a) := by
        simp [Pool.resume,Table.put,diff,active]
      exact ⟨out,.step .refl (.schedule keptSlot hit),lag⟩

theorem prefixes (turn : m.dispatch v = .next q)
    (pair : Lag i t v q x y) (path : Reachable m x z) :
    ∃ out, Reachable m y out ∧ Lag i t v q z out := by
  induction path with
  | refl => exact ⟨_,.refl,pair⟩
  | step _ move ih =>
    obtain ⟨_,prior,keptTurn⟩ := ih
    obtain ⟨out,tail,lag⟩ := track turn keptTurn move
    refine ⟨out,?_,lag⟩
    clear lag
    induction tail with
    | refl => exact prior
    | step _ h ih => exact .step ih h

def Progress (m : Machine Q V F) (x : State Q V F) : Prop :=
  ∀ z, Reachable m x z → (∀ f, z ≠ .fault f) ∧ ∀ s, z = .running s → ∃ y, Step m z y

theorem first (live : r.tasks.read i = some (.live t v)) (bound : i < r.tasks.next)
    (turn : m.dispatch v = .next q) :
    Progress m (.running r) ↔ Progress m (.running (r.resume i t q)) := by
  constructor
  · intro good z path
    apply good z
    induction path with
    | refl => exact .step .refl (.schedule live (by rw [turn];exact .next))
    | step _ h ih => exact .step ih h
  intro good z path
  obtain ⟨_,prior,pair⟩ := prefixes turn (.waiting live bound) path
  cases pair with
  | same => exact good _ prior
  | waiting slot _ =>
    exact ⟨by simp,fun _ _ => ⟨_,.schedule slot (by rw [turn];exact .next)⟩⟩

#print axioms track
#print axioms prefixes
#print axioms first
end Makoto.S1.Tasks.Local
