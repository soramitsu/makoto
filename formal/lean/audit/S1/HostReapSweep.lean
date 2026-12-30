import HostReapRetained

/-! Each collection uses a real join action. It consumes a completed result
    only after it has disappeared from the concrete queue. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results.Reaping
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {s : Pool V} {R : Nat → V → Prop} {P : Nat → Prop}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
    {t u : Table C V} {op : Op} {e : Raw.Event C}

inductive Sweep (x : System C V) : Table C V → Nat → Table C V → Prop where
  | empty (t : Table C V) : Sweep x t 0 t
  | pop {t u : Table C V} {i k : Nat} {v : V} :
      Recorded t i v → valueAt x.pool i = none →
      Sweep x (erase t i) k u → Sweep x t (k+1) u

def Exact (x : System C V) (t : Table C V) := Accurate x t ∧ Sized t ∧ Tidy x t 0

variable {n k : Nat}

theorem below (ok : Backed x) (sizes : Sized t) (same : Accurate x t) (high : Tidy x t n) :
    ∃ k u, k ≤ n ∧ Sweep x t k u ∧ Exact x u := by
  induction n generalizing t with
  | zero => exact ⟨0,t,Nat.le_refl _,.empty _,same,sizes,high⟩
  | succ n ih =>
    by_cases stale : ∃ v, Recorded t n v ∧ valueAt x.pool n = none
    · obtain ⟨v,done,gone⟩ := stale
      obtain ⟨k,u,bound,steps,final⟩ := ih (smaller sizes n)
        (erasedMatch same ok done gone) (lowerErased high)
      exact ⟨k+1,u,Nat.succ_le_succ bound,.pop done gone steps,final⟩
    obtain ⟨k,u,bound,steps,final⟩ :=
      ih sizes same (lower high same (fun v done gone => stale ⟨v,done,gone⟩))
    exact ⟨k,u,Nat.le_succ_of_le bound,steps,final⟩

theorem sweep (ok : Backed x) (sizes : Sized t) (same : Accurate x t) :
    ∃ k u, k ≤ x.pool.next ∧ Sweep x t k u ∧ Exact x u := by
  rw [← same.1.1]
  exact below ok sizes same (allHigh sizes)

variable [DecidableEq V]

theorem replaySweep (ok : Backed x) (same : Accurate x t) (given : Sweep x t k u) :
    Steps (machine cur p b) (2*k) t u := by
  induction given with
  | empty => exact .done _
  | pop done gone _ ih =>
    obtain ⟨q,seen⟩ := current ok
    have two := removeDone (cur := cur) (p := p) (b := b) (visible same.1 seen) done
    have tail := ih (erasedMatch same ok done gone)
    rw [Nat.mul_add,Nat.mul_one]
    cases two with
    | step first second =>
      cases second with
      | step next endStep =>
        cases endStep
        exact .step first (.step next tail)

#print axioms below
#print axioms sweep
#print axioms replaySweep
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results.Reaping
