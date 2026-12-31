import HostTypedWeightedReplay
import HostTypedGuardedDomain

/-! A certificate can establish the leading lower bound. The concrete
    witness must independently satisfy the unmodified declarations.
    No contradiction proof can be used to invent a witness. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Weighted
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


def domain (n : Nat) (g : SpecFn) (w : List Int) (steps : Steps) :=
  let args := basis g.params.length
  signature g w.length && (requirements n g args).any fun rs =>
    rs.all (fun f => decide (0 ≤ Form.run w f)) &&
    (extend rs steps).any (fun ts => leading ts args)

variable {p : Schema.Program} {M : Meaning} {g : SpecFn} {xs w : List Int} {n : Nat}
    {steps : Steps}

theorem witness (ok : domain n g w steps = true) (p : Schema.Program) (M : Meaning) :
    signature g w.length = true ∧ Admitted p M g w := by
  obtain ⟨sig,check⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨rs,guards,h⟩ := (Option.any_eq_true ..).mp check
  refine ⟨sig,(characterized sig guards).mpr ?_⟩
  exact fun _ inside => of_decide_eq_true (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp h).1 _ inside)

theorem positive (ok : domain n g w steps = true)
    (sig : signature g xs.length = true) (pre : Admitted p M g xs) : Domain xs := by
  obtain ⟨rs,guards,h⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨ts,done,bound⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp h).2
  have hit := first bound (preserved ((characterized sig guards).mp pre) done)
  rwa [arity sig,basis_run] at hit

theorem unchanged : domain n g w [] = Guarded.domain n g w := by
  simp only [domain,Guarded.domain,extend,Option.any_some]
  congr 1
  cases requirements n g (basis g.params.length) with
  | none => rfl
  | some _ => exact Bool.and_comm _ _

#print axioms witness
#print axioms positive
#print axioms unchanged
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Weighted
