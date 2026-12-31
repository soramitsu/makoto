import Tasks

/-! Each round requests every task ID up to the round number.
    The table may grow without any predetermined bound. -/
namespace Makoto.S1.Tasks.Fair
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {Q V F : Type} [DecidableEq V] {m : Machine Q V F}
    {initial : State Q V F} {r t : Pool Q V} {i j n : Nat}

def ticket : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 =>
    let (i,d) := ticket n
    if i = 0 then (d+1,d+1) else (i-1,d)

theorem advance (k : Nat) (room : k ≤ (ticket n).1) :
    ticket (n+k) = ((ticket n).1-k,(ticket n).2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have positive : (ticket n).1-k ≠ 0 := by omega
    rw [Nat.add_succ,ticket,ih (by omega)]
    simp only [if_neg positive,Nat.sub_sub]

theorem reaches (start d : Nat) :
    ∃ n, start ≤ n ∧ (ticket n).1 = 0 ∧ d ≤ (ticket n).2 := by
  induction d with
  | zero =>
    refine ⟨start+(ticket start).1,by omega,?_⟩
    rw [advance _ (Nat.le_refl _)]
    simp
  | succ d ih =>
    obtain ⟨k,late,done,large⟩ := ih
    have next : ticket (k+1) = ((ticket k).2+1,(ticket k).2+1) := by simp [ticket,done]
    refine ⟨k+1+(ticket (k+1)).1,by omega,?_⟩
    rw [advance _ (Nat.le_refl _),next]
    simp [large]

theorem turns (start i : Nat) : ∃ n, start ≤ n ∧ (ticket n).1 = i := by
  obtain ⟨k,late,done,large⟩ := reaches start i
  have next : ticket (k+1) = ((ticket k).2+1,(ticket k).2+1) := by simp [ticket,done]
  refine ⟨k+1+((ticket (k+1)).1-i),by omega,?_⟩
  rw [advance _ (Nat.sub_le ..),next]
  simp only
  omega

#print axioms advance
#print axioms reaches
#print axioms turns
end Makoto.S1.Tasks.Fair
