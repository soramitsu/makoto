import NestSyntax

/-! A sum and the final counter are correlated. At the leaf the sum is
the preceding prefix plus that counter. Ordering a pair of endpoints
depends only on the prefix. Track its extremes instead of enumerating
a product of machine-word domains. -/
namespace Makoto.S1.Nest
open Grid (Index)

variable {q : Shape} {lo hi u k w : Nat}

theorem load_inside {a : Load} {ns : List Nat} (h : u ≤ hi) (le : k ≤ w)
    (upper : a.Fits ns w (hi+w)) : a.Fits ns k (u+k) := by
  cases b : a.index.inner <;> simp [Load.Fits,Index.atPoint,Index.base,b] at upper ⊢ <;> omega

theorem arg_inside {a : Grid.Arg} {ns : List Nat} (l : lo ≤ u) (h : u ≤ hi) (le : k ≤ w)
    (lower : a.Fits ns 0 lo) (upper : a.Fits ns w (hi+w)) : a.Fits ns k (u+k) := by
  cases b : a.lo.inner <;> cases c : a.hi.inner <;>
    simp [Grid.Arg.Fits,Index.atPoint,Index.base,b,c] at lower upper ⊢ <;> omega

theorem call_inside {g : Grid.Call} {ns : List Nat} (l : lo ≤ u) (h : u ≤ hi) (le : k ≤ w)
    (lower : g.Fits ns 0 lo) (upper : g.Fits ns w (hi+w)) : g.Fits ns k (u+k) :=
  ⟨arg_inside l h le lower.1 upper.1,arg_inside l h le lower.2.1 upper.2.1,
   arg_inside l h le lower.2.2 upper.2.2⟩

theorem extra_inside (h : u ≤ hi) (le : k ≤ w) (upper : q.ExtraFits w (hi+w)) :
    q.ExtraFits k (u+k) := by
  unfold Shape.ExtraFits at *
  split at * <;> first | trivial | exact ⟨load_inside h le upper.1,load_inside h le upper.2⟩

theorem Shape.interior (l : lo ≤ u) (h : u ≤ hi) (le : k ≤ w)
    (lower : q.Fits 0 lo) (upper : q.Fits w (hi+w)) : q.Fits k (u+k) :=
  ⟨load_inside h le upper.1,load_inside h le upper.2.1,
   call_inside l h le lower.2.2.1 upper.2.2.1,call_inside l h le lower.2.2.2.1 upper.2.2.2.1,
   extra_inside h le upper.2.2.2.2⟩

def Shape.scan (q : Shape) (lo hi w : Nat) : List Layer → Bool
  | [] => decide (q.Fits 0 lo ∧ q.Fits w (hi+w))
  | d::ds => decide (d.seed q.l q.m ≤ d.cap) && (decide (d.cap = 0) ||
    (decide (hi+w+(d.cap-1) < 2^64) && q.scan lo (hi+w) (d.cap-1) ds))

theorem Shape.scan_iff (ds : List Layer) (ord : lo ≤ hi) :
    q.scan lo hi w ds = true ↔
      ∀ u, lo ≤ u → u ≤ hi → ∀ k, k ≤ w → q.Accept (u+k) k ds := by
  induction ds generalizing hi w with
  | nil =>
    simp only [scan,Accept,decide_eq_true_eq]
    constructor
    · rintro ⟨x,y⟩ _ l h _ le
      exact interior l h le x y
    exact fun all => ⟨all lo (Nat.le_refl _) ord 0 (Nat.zero_le _),
      all hi ord (Nat.le_refl _) w (Nat.le_refl _)⟩
  | cons d ds ih =>
    simp only [scan,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Accept,ih (hi := hi+w)
      (by omega)]
    constructor
    · rintro ⟨start,tail⟩ u l h k le
      refine ⟨start,?_⟩
      intro n lt
      rcases tail with empty | ⟨small,rest⟩
      · omega
      exact ⟨by omega,rest (u+k) (by omega) (by omega) n (by omega)⟩
    intro all
    have top := all hi ord (Nat.le_refl _) w (Nat.le_refl _)
    refine ⟨top.1,?_⟩
    by_cases z : d.cap = 0
    · exact .inl z
    refine .inr ⟨(top.2 (d.cap-1) (by omega)).1,?_⟩
    intro a l h n le
    have point := all (min a hi) (by omega) (by omega) (a-hi) (by omega)
    rw [show min a hi + (a-hi) = a by omega] at point
    exact (point.2 n (by omega)).2

def Shape.intervalOK (q : Shape) := q.scan 0 0 0 q.layers

theorem Shape.safe_iff (q : Shape) : q.Safe ↔ q.intervalOK = true := by
  simp [intervalOK,scan_iff _ (Nat.le_refl 0),Safe]

theorem Shape.interval_iff (q : Shape) :
    (q.Safe ∧ q.PostsOK) ↔ (q.intervalOK && decide q.PostsOK) = true := by
  simp [safe_iff]

end Makoto.S1.Nest
