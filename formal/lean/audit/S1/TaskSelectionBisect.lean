import TaskSelectionTotal

/-! Bisect a known interval of transition budgets. An unresolved
    midpoint leaves the computation open. No monotonicity assumption
    is needed to find neighboring negative and positive answers. -/
namespace Makoto.S1.Tasks.Selection.Terminal.Search
set_option autoImplicit false

def splitBound (ask : Nat → Option Bool) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | steps+1, lo, hi => do
    if hi = lo+1 then return hi
    let mid := (lo+hi)/2
    if ← ask mid then splitBound ask steps lo mid
    else splitBound ask steps mid hi

variable {ask : Nat → Option Bool} {lo hi steps : Nat}

theorem between (decided : ∀ k, ∃ v, ask k = some v)
    (left : ask lo = some false) (right : ask hi = some true)
    (sep : lo < hi) (room : hi ≤ lo+steps) :
    ∃ k, splitBound ask steps lo hi = some (k+1) ∧ lo ≤ k ∧ k < hi ∧
      ask k = some false ∧ ask (k+1) = some true := by
  induction steps generalizing lo hi with
  | zero => omega
  | succ steps ih =>
    by_cases adj : hi = lo+1
    · subst hi
      exact ⟨lo,by simp [splitBound],Nat.le_refl _,Nat.lt_succ_self _,left,right⟩
    obtain ⟨flag,read⟩ := decided ((lo+hi)/2)
    cases flag with
    | false =>
      obtain ⟨k,got,l,r,a,b⟩ := ih read right (by omega) (by omega)
      exact ⟨k,by simpa [splitBound,adj,read] using got,by omega,r,a,b⟩
    | true =>
      obtain ⟨k,got,l,r,a,b⟩ := ih left read (by omega) (by omega)
      exact ⟨k,by simpa [splitBound,adj,read] using got,l,by omega,a,b⟩

#print axioms between
end Makoto.S1.Tasks.Selection.Terminal.Search
