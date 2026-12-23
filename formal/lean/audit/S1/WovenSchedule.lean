import WovenLoop

/-! Every pair of decremented counters costs one or two allocations.
An oracle grant writes the same byte to a given destination regardless
of which visit reaches it. All slices read the original donor root. -/
namespace Makoto.S1.Woven
open Forest (Roots)

def Shape.schedule (q : Shape) (oracle : Heap.Oracle) (x bias : Int) (i j : Nat) :=
  tour q oracle x (fun k => tour q oracle x (q.visit oracle x bias k) j) i

variable {q : Shape} {oracle : Heap.Oracle} {x bias : Int} {visit : Visit}
  {a : Roots} {i j k r c : Nat} {ks : List Nat}

theorem tour_bounds (l h : Nat)
    (each : ∀ n < i, ∀ d b, l ≤ (visit n d b).length ∧ (visit n d b).length ≤ h) :
    i*l ≤ (tour q oracle x visit i c a).length ∧ (tour q oracle x visit i c a).length ≤ i*h := by
  induction i generalizing c a with
  | zero => simp [tour]
  | succ i ih =>
    have part := each i (by omega) c a
    have tail := ih (c := c+(visit i c a).length) (a := effect q oracle x (visit i c a) c a)
      (fun k lt => each k (by omega))
    simp only [tour,List.length_append,Nat.succ_mul]
    omega

theorem schedule_bounds :
    let xs := q.schedule oracle x bias i j c a
    i*j ≤ xs.length ∧ xs.length ≤ i*(j*2) := by
  apply tour_bounds
  intro n _ d b
  simpa only [Nat.mul_one] using tour_bounds (q := q) (x := x) (oracle := oracle) (i := j)
    (c := d) (a := b) (visit := q.visit oracle x bias n) 1 2 (by
      intros; simp only [Shape.visit]; split <;> split <;> simp)

theorem tour_all {P : Nat → Prop}
    (each : ∀ n < i, ∀ d b, ∀ k ∈ visit n d b, P k) :
    ∀ k ∈ tour q oracle x visit i c a, P k := by
  induction i generalizing c a with
  | zero => simp [tour]
  | succ i ih =>
    intro k mem
    rw [tour] at mem
    rcases List.mem_append.mp mem with hit | more
    · exact each i (by omega) _ _ k hit
    exact ih (fun j lt => each j (by omega)) _ more

def Within (q : Shape) (ks : List Nat) :=
  ∀ k ∈ ks, ∀ j < q.n, k < Forest.size q.sizes j

theorem within (safe : q.Safe) (l : q.low ≤ bias) (h : bias ≤ q.high)
    (u : i ≤ q.u) (v : j ≤ q.v) : Within q (q.schedule oracle x bias i j c a) := by
  apply tour_all
  intro m lm d b
  apply tour_all
  intro n ln e t k mem r lt
  obtain ⟨one,two⟩ := Shape.room safe (Nat.lt_of_lt_of_le lm u) (Nat.lt_of_lt_of_le ln v) l h
  simp only [Shape.visit,List.mem_cons] at mem
  rcases mem with rfl | later
  · exact Nat.lt_of_lt_of_le (one.bound lt).1 (one.bound lt).2
  split at later <;> split at later <;>
    simp only [List.mem_singleton,List.not_mem_nil] at later <;> first | contradiction | subst k
  all_goals exact Nat.lt_of_lt_of_le (two.bound lt).1 (two.bound lt).2

def hit (oracle : Heap.Oracle) (i : Nat) : List Nat → Nat → Bool
  | [],_ => false
  | k::ks,c => (i == k && oracle c) || hit oracle i ks (c+1)

def Origin (q : Shape) (oracle : Heap.Oracle) (x : Int) (ks : List Nat)
    (c : Nat) (a b : Roots) :=
  ∀ r < q.n, ∀ i, (b r)[i]? =
    if r ≠ 0 ∧ hit oracle i ks c then
      if r = 1 then some (.num .u8 x) else (a 0)[i]? else (a r)[i]?

theorem change_at (root : r < q.n) :
    change q a k x r = if r = 0 then a r else
      (a r).set k (WideMix.stored x (WideMix.donor a k) r) :=
  ScatterMix.distinct_effect root

theorem origin (b : q.Bounded) (ok : Within q ks)
    (lens : ∀ r < q.n, (a r).length = Forest.size q.sizes r) :
    Origin q oracle x ks c a (effect q oracle x ks c a) := by
  induction ks generalizing c a with
  | nil => simp [Origin,effect,hit]
  | cons k ks ih =>
    let t := if oracle c then change q a k x else a
    have lt : 0 < q.n := Nat.lt_of_lt_of_le (by decide) b.1
    have same : t 0 = a 0 := by unfold t; split <;> simp [change_at lt]
    have fits (r : Nat) (h : r < q.n) : k < (a r).length := by
      rw [lens r h]; exact ok _ List.mem_cons_self _ h
    have len (r : Nat) (h : r < q.n) : (t r).length = Forest.size q.sizes r := by
      unfold t; split
      · simp [change_at h,apply_ite List.length,lens r h]
      exact lens r h
    intro r root i
    have tail := ih (c := c+1) (fun _ h => ok _ (List.mem_cons_of_mem k h)) len r root i
    simp only [effect,hit,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
    rw [tail,same]
    by_cases written : r ≠ 0 ∧ hit oracle i ks (c+1)
    · simp [written.1,written.2]
    rw [if_neg written]
    by_cases zero : r = 0
    · subst r; simp [same]
    have no : hit oracle i ks (c+1) = false := Bool.eq_false_iff.mpr fun h => written ⟨zero,h⟩
    by_cases eq : i = k
    · subst i
      cases draw : oracle c <;>
        simp [t,draw,zero,no,change_at root,WideMix.stored,WideMix.donor,fits r root,fits 0 lt,
          apply_ite some]
    cases draw : oracle c <;> simp [t,draw,zero,no,eq,change_at root,List.getElem?_set_ne (Ne.symm eq)]

end Makoto.S1.Woven
