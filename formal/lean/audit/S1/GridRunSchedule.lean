import GridRunRanges
import ForestRun

/-! Build the schedule from the current arrays and the oracle, without
consulting execution frames. Both countdowns thread forward the array
effects and all allocation attempts, including refusals. -/
namespace Makoto.S1.Grid
open Forest (Roots Attempts effect Within)

abbrev Visit := Nat → Nat → Roots → Attempts

def tour (oracle : Heap.Oracle) (x : Int) (visit : Visit) : Visit
  | 0,_,_ => []
  | k+1,cursor,a =>
    let xs := visit k cursor a
    xs ++ tour oracle x visit k (cursor+xs.length) (effect oracle x xs cursor a)

def Shape.takeYes (q : Shape) (n k : Nat) (a : Roots) : Bool :=
  match (a q.root)[q.index.atPoint n k]? with
  | some (.scalar (.num .u8 y)) => decide (0 ≤ y ∧ y < q.threshold)
  | _ => false

theorem Shape.takeYes_positive {q : Shape} {n k : Nat} {a : Roots}
    (take : q.takeYes n k a = true) : 0 < q.threshold := by
  unfold takeYes at take
  split at take
  · have := of_decide_eq_true take
    omega
  contradiction

def Shape.pick (q : Shape) (n k : Nat) (a : Roots) : Call :=
  if q.takeYes n k a then q.yes else q.no

def Shape.visit (q : Shape) (n : Nat) : Visit := fun k _ a =>
  [(0,(q.pick n k a).atPoint n k)]

def Shape.row (q : Shape) (oracle : Heap.Oracle) (x : Int) (j : Nat) : Visit :=
  fun n => tour oracle x (q.visit n) j

def Shape.schedule (q : Shape) (oracle : Heap.Oracle) (x : Int) (i j cursor : Nat) (a : Roots) :=
  tour oracle x (q.row oracle x j) i cursor a

variable {oracle : Heap.Oracle} {x : Int} {a : Roots} {q : Shape}
  {i j cursor r : Nat} {visit : Visit}

private theorem tour_length (k : Nat)
    (count : ∀ n c b, (visit n c b).length = k) :
    (tour oracle x visit i cursor a).length = i*k := by
  induction i generalizing cursor a with
  | zero => simp [tour]
  | succ i ih => rw [tour,List.length_append,ih,count,Nat.succ_mul,Nat.add_comm]

theorem Shape.schedule_length :
    (q.schedule oracle x i j cursor a).length = i*j := by
  apply tour_length
  intro n c b
  simpa only [row,Nat.mul_one] using
    (tour_length (oracle := oracle) (x := x) (i := j) (cursor := c) (a := b)
      (visit := q.visit n) 1 (fun _ _ _ => rfl))

private theorem tour_all {p : Nat × Forest.Call → Prop}
    (each : ∀ k < i, ∀ c b, ∀ u ∈ visit k c b, p u) :
    ∀ u ∈ tour oracle x visit i cursor a, p u := by
  induction i generalizing cursor a with
  | zero => simp [tour]
  | succ i ih =>
    intro u mem
    rw [tour] at mem
    rcases List.mem_append.mp mem with first | tail
    · exact each i (by omega) _ _ u first
    exact ih (fun k lt => each k (by omega)) u tail

theorem Shape.within (bounded : q.Bounded) (safe : q.Safe) (pre : i ≤ q.l) (pre' : j ≤ q.m) :
    Within q.sizes (q.schedule oracle x i j cursor a) := by
  obtain ⟨tiny,_,_,_,_,_,_,_,yes,no,_⟩ := bounded
  obtain ⟨outer,inner,fit⟩ := safe
  apply tour_all
  intro n lt c b
  apply tour_all
  intro k small d e u mem
  have bound := inner (by omega)
  have pair := (fit n (by omega) k (by omega)).2
  obtain rfl := List.mem_singleton.mp mem
  simp only [pick]
  split
  · rename_i take
    exact Call.specialize tiny yes (pair.1 (takeYes_positive take))
  exact Call.specialize tiny no pair.2

theorem Shape.untouched (root : r < q.sizes.length) (off : r ∉ q.cuts) :
    effect oracle x (q.schedule oracle x i j cursor a) cursor a r = a r := by
  have free : (q.yes.writes r || q.no.writes r) = false := by
    cases h : q.yes.writes r || q.no.writes r
    · rfl
    exact False.elim (off (mem_cuts.mpr ⟨root,h⟩))
  simp only [Call.writes,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at free
  have keep : ∀ u ∈ q.schedule oracle x i j cursor a, r ≠ u.2.a.root ∧ r ≠ u.2.c.root := by
    apply tour_all
    intro n _ c b
    apply tour_all
    intro k _ d e u mem
    obtain rfl := List.mem_singleton.mp mem
    simp only [pick]
    split
    · exact ⟨Ne.symm free.1.1,Ne.symm free.1.2⟩
    exact ⟨Ne.symm free.2.1,Ne.symm free.2.2⟩
  generalize q.schedule oracle x i j cursor a = ys at *
  induction ys generalizing cursor a with
  | nil => rfl
  | cons pair more ih =>
    obtain ⟨k,g⟩ := pair
    have first := keep _ List.mem_cons_self
    have tail : ∀ u ∈ more, r ≠ u.2.a.root ∧ r ≠ u.2.c.root :=
      fun u m => keep u (List.mem_cons_of_mem _ m)
    rw [effect,ih tail]
    split
    · rw [Forest.Call.changed,if_neg first.1,if_neg first.2]
    rfl

end Makoto.S1.Grid
