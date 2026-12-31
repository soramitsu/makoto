import HostTypedDurationSharp
import HostTaskCheckpoint

/-! An accepted scheduler segment need not bound the entire
    computation. Positive renewal at every cut supplies exactly
    the finite successor lists needed by the deadline proof. -/
namespace Makoto.S1.Tasks.Duration
open Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {Q V F : Type} [DecidableEq V] {m : Machine Q V F}
    {s t u : State Q V F} {r : Pool Q V} {n k : Nat} {test : V → Prop}

variable {b : Answers Q V F} {pass : V → Bool} {cut : Pool Q V → Bool}

theorem renews (ok : Exact m b) (closed : Renew.Closed m b pass cut)
    (first : Renew.Ready m b pass cut s) (run : Reachable m s t) :
    Renew.Ready m b pass cut t := by
  induction run with
  | refl => exact first
  | step _ step ih => exact Renew.nextReady ok closed ih step

theorem checkedChoice (ok : Exact m b) (closed : Renew.Closed m b pass cut)
    (first : Renew.Ready m b pass cut s) : Choice m test s := by
  apply finiteChoice
  intro r path
  obtain ⟨valid,n,success⟩ := renews ok closed first path
  simp only [Renew.segment,Option.bind_eq_bind,Option.bind_eq_some_iff] at success
  obtain ⟨xs,found,_⟩ := success
  exact ⟨xs,fun _ => successors ok valid found⟩

theorem cutoff (law : Safe m test s)
    (paths : ∀ k t, Path m k s t → k ≤ n) : Bound.finishes m test n s := by
  induction n generalizing s with
  | zero =>
    have head := law _ .refl
    cases s with
    | fault => contradiction
    | exit => exact head
    | running =>
      obtain ⟨_,go⟩ := head
      exact False.elim (Nat.not_succ_le_zero 0 (paths _ _ (.next go .refl)))
  | succ k ih =>
    have head := law _ .refl
    cases s with
    | fault => contradiction
    | exit => exact head
    | running =>
      exact ⟨head,fun _ go => ih (suffix law go) fun _ _ path =>
        Nat.le_of_succ_le_succ (paths _ _ (.next go path))⟩

theorem funded (done : Limited m test s) :
    Complete m test s ∧ ∀ t, Reachable m s t → Sharp m test t := by
  have later (t : State Q V F) (run : Reachable m s t) : Limited m test t := by
    induction run with
    | refl => exact done
    | step _ step ih => exact limits ih step
  have all := complete (correct done) (fun r run _ no => False.elim (no (later _ run)))
  exact ⟨all,fun t run => (all.2 t run).mpr (stops (later t run))⟩

#print axioms renews
#print axioms checkedChoice
#print axioms cutoff
#print axioms funded
end Makoto.S1.Tasks.Duration
