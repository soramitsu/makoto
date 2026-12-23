import WideMixSyntax
import ForestRunStep

/-! Each successful range check installs two new indices. At the end
of the sweep all of them are simultaneously available on the caller. -/
namespace Makoto.S1.WideMix
open Forest (Roots State)
open Chain (Ends)

def ranges (q : Shape) : Nat → Frame → Option Frame
  | 0,s => some s
  | j+1,s => do
    let t ← ranges q j s
    Chain.checkRange (j+2) q.n (slots q.n j) j (q.stop j) t

def CheckedAt (q : Shape) (s : Frame) (k upto : Nat) :=
  ∀ j < upto, Ends s (slots q.n j) k (q.stop j)

variable {q : Shape} {s : Frame} {a : Roots} {m k : Nat}

theorem ranges_ok (b : q.Bounded) (ok : q.Safe) (base : State q.sizes s a)
    (idx : s q.n = some (.num .usize k)) (le : k ≤ q.limit) (count : m ≤ q.n) :
    ∃ t, ranges q m s = some t ∧ CheckedAt q t k m ∧
      ∀ i, i < q.n+4 ∨ slots q.n m ≤ i → t i = s i := by
  induction m with
  | zero => exact ⟨s,rfl,fun _ h => False.elim (by omega),fun _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨t,prior,ends,off⟩ := ih (by omega)
    obtain ⟨l,h⟩ := Shape.room ok le count
    have cursor := (off _ (.inl (show q.n < q.n+4 by omega))).trans idx
    have root := (off _ (.inl (show j < q.n+4 by omega))).trans (base.root _ count)
    obtain ⟨u,run,now,keep⟩ := Chain.check_ok (j+2) (slots q.n j) cursor root
      ((base.typed _ count).live .read) (Nat.le_of_lt l) (by rw [base.len _ count]; exact h)
      (Shape.stop_small b j)
    refine ⟨u,?_,?_,?_⟩
    · rw [ranges,prior]
      exact run
    · intro i lt
      by_cases eq : i = j
      · subst i
        exact now
      exact (ends i (by omega)).agree
        (keep _ (.inl (by unfold slots; omega))) (keep _ (.inl (by unfold slots; omega)))
    intro i far
    unfold slots at far keep off
    exact (keep _ (by omega)).trans (off _ (by omega))

theorem saved (s : Frame) (n i : Nat) :
    Mixed.caller s (plan n) i = if n+3 = i then none else s i := by
  simp [Mixed.caller,Mixed.Plan.moved,plan,Mixed.moving]

theorem saved_state (base : State q.sizes s a) :
    State q.sizes (Mixed.caller s (plan q.n)) a :=
  base.agree fun _ _ => by rw [saved,if_neg (by unfold Shape.n; omega)]

theorem CheckedAt.saved (indices : CheckedAt q s k q.n) :
    CheckedAt q (Mixed.caller s (plan q.n)) k q.n := by
  intro j lt
  apply (indices _ lt).agree <;> rw [WideMix.saved,if_neg (by unfold slots; omega)]

end Makoto.S1.WideMix
