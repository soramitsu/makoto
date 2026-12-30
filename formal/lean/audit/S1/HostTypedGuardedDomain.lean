import HostTypedGuardedExpressions
import HostTypedSymbolicBody

/-! Every declaration needs an actual integer witness satisfying
    all of its preconditions. Its leading bound is deduced from them,
    rather than added as another premise of the resulting equation. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


def signature (g : SpecFn) (k : Nat) : Bool :=
  decide (g.ret = .MathInt ∧ g.body.ty = .MathInt ∧ g.params.length = k ∧
    g.params = List.range g.locals.length) &&
    g.locals.all (fun l => decide (l.ty = .MathInt))

def leading (rs : Rows) : List Form → Bool
  | [] => false
  | first::_ => enough rs first

def domain (n : Nat) (g : SpecFn) (witness : List Int) :=
  let args := basis g.params.length
  signature g witness.length && (requirements n g args).any fun rs =>
    leading rs args && rs.all (fun f => decide (0 ≤ Form.run witness f))

variable {p : Schema.Program} {M : Meaning} {g : SpecFn} {xs w : List Int} {n : Nat}
    {rs : Rows} {args : List Form}

theorem arity (ok : signature g n = true) : g.params.length = n := by
  simp only [signature,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.1.2.2.1

theorem first (hit : leading rs args = true) (facts : Holds xs rs) :
    Domain (args.map (Form.run xs)) := by
  cases args with
  | nil => contradiction
  | cons a tail => exact nonnegative facts hit

theorem characterized (sig : signature g xs.length = true)
    (hit : requirements n g (basis g.params.length) = some rs) :
    Admitted p M g xs ↔ Holds xs rs := by
  have iff := exactDomain p M hit xs
  rw [arity sig,basis_run] at iff
  exact iff

theorem witness (ok : domain n g w = true) (p : Schema.Program) (M : Meaning) :
    signature g w.length = true ∧ Admitted p M g w := by
  obtain ⟨sig,check⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨rs,guards,h⟩ := (Option.any_eq_true ..).mp check
  refine ⟨sig,(characterized sig guards).mpr ?_⟩
  exact fun _ inside => of_decide_eq_true (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp h).2 _ inside)

theorem positive (ok : domain n g w = true) (sig : signature g xs.length = true)
    (pre : Admitted p M g xs) : Domain xs := by
  obtain ⟨rs,guards,h⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp ok).2
  have hit := first (Bool.and_eq_true_iff.mp h).1 ((characterized sig guards).mp pre)
  rwa [arity sig,basis_run] at hit

theorem impossible (none : ∀ xs, signature g xs.length = true → ¬ Admitted p M g xs)
    (n : Nat) (w : List Int) : domain n g w = false := by
  cases ok : domain n g w with
  | false => rfl
  | true =>
    obtain ⟨sig,hit⟩ := witness ok p M
    exact False.elim (none w sig hit)

#print axioms characterized
#print axioms witness
#print axioms positive
#print axioms impossible
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded
