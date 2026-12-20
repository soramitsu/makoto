import WeightedPaths

/-! A sufficient finite check. Bound every intermediate sum, including
those before an empty loop. At the leaf, the sum has the form u + k*w
where u and k range independently. Check the corners of that rectangle
without treating the sum as independent of k. -/
namespace Makoto.S1.Weighted
open Grid (Arg Call Index)

variable {lo hi u k m w : Nat} {ns : List Nat} {g : Guard} {q : Shape}

def corners (p : Nat → Nat → Prop) (lo hi m w : Nat) :=
  p 0 lo ∧ p 0 hi ∧ p m (lo+m*w) ∧ p m (hi+m*w)

theorem arg_inside {x : Arg} (l : lo ≤ u) (h : u ≤ hi) (b : k ≤ m)
    (ok : corners (x.Fits ns) lo hi m w) : x.Fits ns k (u+k*w) := by
  have mul := Nat.mul_le_mul_right w b
  by_cases z : w = 0
  · subst w
    cases i : x.lo.inner <;> cases j : x.hi.inner <;>
      simp [corners,Arg.Fits,Index.atPoint,Index.base,i,j] at ok ⊢ <;> omega
  have low := Nat.mul_le_mul_left k (show 1 ≤ w by omega)
  have high := Nat.mul_le_mul_left (m-k) (show 1 ≤ w by omega)
  rw [Nat.mul_one,Nat.sub_mul] at high
  cases i : x.lo.inner <;> cases j : x.hi.inner <;>
    simp [corners,Arg.Fits,Index.atPoint,Index.base,i,j] at ok ⊢ <;> omega

theorem call_inside {c : Call} (l : lo ≤ u) (h : u ≤ hi) (b : k ≤ m)
    (ok : corners (c.Fits ns) lo hi m w) : c.Fits ns k (u+k*w) := by
  obtain ⟨x,y,z,t⟩ := ok
  exact ⟨arg_inside l h b ⟨x.1,y.1,z.1,t.1⟩,
    arg_inside l h b ⟨x.2.1,y.2.1,z.2.1,t.2.1⟩,
    arg_inside l h b ⟨x.2.2,y.2.2,z.2.2,t.2.2⟩⟩

instance (c : Call) (ns : List Nat) (lo hi m w : Nat) :
    Decidable (corners (c.Fits ns) lo hi m w) := by unfold corners; infer_instance

def Shape.checkLeaf (q : Shape) (lo hi m w : Nat) :=
  q.guard.check q.sizes m (hi+m*w) [] fun b _ =>
    decide (corners ((if b then q.yes else q.no).Fits q.sizes) lo hi m w)

theorem Shape.checkedLeaf (l : lo ≤ u) (h : u ≤ hi) (b : k ≤ m)
    (ok : q.checkLeaf lo hi m w = true) : q.Fits k (u+k*w) := by
  intro a _ _
  have init : History.TrueAt [] k (u+k*w) a := by simp [History.TrueAt]
  obtain ⟨safe,_,_,call⟩ :=
    Guard.checked init b (Nat.add_le_add h (Nat.mul_le_mul_right w b)) ok
  exact ⟨safe,call_inside l h b (of_decide_eq_true call)⟩

def Shape.scan (q : Shape) (lo hi m w : Nat) : List Layer → Bool
  | [] => q.checkLeaf lo hi m w
  | d::ds => decide (d.seed q.l q.m ≤ d.cap) && (decide (d.cap = 0) ||
      (decide (d.next (hi+m*w) (d.cap-1) < 2^64) &&
       q.scan (lo+d.bias) (hi+m*w+d.bias) (d.cap-1) d.weight ds))

theorem Shape.scan_sound (ds : List Layer) (l : lo ≤ u) (h : u ≤ hi) (b : k ≤ m)
    (ok : q.scan lo hi m w ds = true) : q.Accept (u+k*w) k ds := by
  induction ds generalizing lo hi u k m w with
  | nil => exact checkedLeaf l h b ok
  | cons d ds ih =>
    simp only [scan,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    refine ⟨ok.1,?_⟩
    intro n lt
    have le : n ≤ d.cap-1 := by omega
    have upper := Nat.add_le_add h (Nat.mul_le_mul_right w b)
    have lower : lo ≤ u+k*w := by omega
    obtain empty | ⟨small,tail⟩ := ok.2
    · omega
    exact ⟨Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_right upper _)
      (Nat.mul_le_mul_right d.weight le)) small,
      ih (Nat.add_le_add_right lower _) (Nat.add_le_add_right upper _) le tail⟩

def Shape.intervalOK (q : Shape) := q.scan 0 0 0 0 q.layers && decide q.PostsOK

theorem Shape.interval_sound (ok : q.intervalOK = true) : q.Safe ∧ q.PostsOK := by
  rw [intervalOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨scan_sound q.layers (Nat.le_refl 0) (Nat.le_refl 0) (Nat.le_refl 0) ok.1,ok.2⟩

end Makoto.S1.Weighted
