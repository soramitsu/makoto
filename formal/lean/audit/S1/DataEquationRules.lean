import DataEquationJoin

/-! Prove an equivalence or equality directly, or transport an
    existing hypothesis along the same checked equations. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

def agrees (p : Program) (n : Nat) : Term → Bool
  | .bin .iff a b => meetAt p true n a b
  | .bin .eq a b => meetAt p false n a b
  | _ => false

def byEquation (p : Program) (n : Nat) (g : Obligation) :=
  solved p n g || agrees p n g.claim ||
    g.hyps.any (fun h => meetAt p true n g.claim h)

variable {p : Program} [m : Meaning] {n : Nat} {g : Obligation} {t : Term}

theorem derived (facts : Follows p m) (ρ : Valuation) (ok : agrees p n t = true) :
    t.holds p ρ := by
  unfold agrees at ok
  split at ok
  · rw [Term.holdsIff]; exact equivalent facts ρ ok
  · rw [Term.holdsEq]; exact equal facts ρ ok
  · contradiction

theorem validEquation (facts : Follows p m) (ok : byEquation p n g = true) : g.Valid p := by
  simp only [byEquation,Bool.or_eq_true,List.any_eq_true] at ok
  rcases ok with (old | direct) | ⟨h,mem,link⟩
  · exact sound facts old
  · exact fun ρ _ _ => derived facts ρ direct
  · exact fun ρ _ hs => (equivalent facts ρ link).mpr (hs h mem)

#print axioms derived
#print axioms validEquation
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
