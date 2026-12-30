import HostTypedGuardedGoals
import HostTypedWeightedReplay

/-! A goal uses the facts reconstructed from the original hypotheses
    of that particular goal. A malformed derivation fails even if an
    independent proof rule could settle the same claim. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Weighted
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


def prove (p : Schema.Program) (t : Table) (n : Nat) (vs : List Var)
    (hs : List Term) (q : Term) (steps : Steps) :=
  let rs := learn (expression p t n [] vs n) hs
  (extend rs steps).any fun facts =>
    contradictory facts ||
    (rows (expression p t n facts vs n) q).any (implies facts) ||
    Driver.prove p n hs q

variable [M : Meaning] {p : Schema.Program} {t : Table} {n : Nat} {steps : Steps}
    {ρ : Valuation} {vs : List Var} {q : Term} {hs : List Term} {g : Obligation}

theorem proved (eqs : Follows p M) (all : ∀ c, Law p t M c)
    (well : ∀ v ∈ vs, Fit p false v.ty (ρ v.name)) (facts : ∀ h ∈ hs, h.holds p ρ)
    (ok : prove p t n vs hs q steps = true) : q.holds p ρ := by
  obtain ⟨ts,proof,hit⟩ := (Option.any_eq_true ..).mp ok
  have current := learned (exactValues all well empty n n) facts
  have full := preserved current proof
  rcases Bool.or_eq_true_iff.mp hit with combined | direct
  · rcases Bool.or_eq_true_iff.mp combined with contra | symbolic
    · exact False.elim (impossible contra full)
    obtain ⟨gs,generated,pass⟩ := (Option.any_eq_true ..).mp symbolic
    exact (exactRows (exactValues all well full n n) generated).mpr (implied full pass)
  exact Driver.proved eqs facts direct

theorem goalValid (eqs : Follows p M) (all : ∀ c, Law p t M c)
    (ok : prove p t n g.binders g.hyps g.claim steps = true) : g.Valid p :=
  fun _ well facts => proved eqs all well facts ok

omit M in
theorem rejected (bad : extend (learn (expression p t n [] vs n) hs) steps = none) :
    prove p t n vs hs q steps = false := by simp only [prove,bad,Option.any_none]

#print axioms proved
#print axioms goalValid
#print axioms rejected
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Weighted
