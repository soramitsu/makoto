import WeightedRunCode
import WeightedBytes

/-! Follow the array contents from one visit to the next. A new
comparison can observe a byte written on an earlier allocation.
Only the call selected by these current bytes needs to fit. -/
namespace Makoto.S1.Weighted
open Forest (Roots Attempts effect Within)

def Shape.traverse (q : Shape) (oracle : Heap.Oracle) (x : Int) (i j : Nat) :
    List Layer → Nat → Nat → Nat → Roots → Attempts
  | [],sum,last,_,a => [(0,(q.pick last sum a).atPoint last sum)]
  | l::ls,sum,_,cursor,a =>
    Grid.tour oracle x (fun k => q.traverse oracle x i j ls (l.next sum k) k) (l.seed i j) cursor a

def Shape.schedule (q : Shape) (oracle : Heap.Oracle) (x : Int) (i j cursor : Nat) (a : Roots) :=
  q.traverse oracle x i j q.layers 0 0 cursor a

def draws (i j : Nat) : List Layer → Nat
  | [] => 1
  | l::ls => l.seed i j * draws i j ls

variable {q : Shape} {oracle : Heap.Oracle} {x : Int} {a : Roots} {ls : List Layer}
  {i j sum last cursor r : Nat}

theorem Layer.seed_le (l : Layer) {m n : Nat} (hi : i ≤ m) (hj : j ≤ n) :
    l.seed i j ≤ l.seed m n := by
  unfold seed
  split <;> assumption

theorem Shape.schedule_length :
    (q.schedule oracle x i j cursor a).length = draws i j q.layers := by
  unfold schedule
  generalize q.layers = layers
  suffices ∀ sum last, (q.traverse oracle x i j layers sum last cursor a).length =
      draws i j layers from this 0 0
  induction layers generalizing cursor a with
  | nil => intros; rfl
  | cons l ls ih =>
    intro sum last
    rw [traverse,draws]
    exact Grid.tour_length _ (fun _ _ _ => ih _ _)

variable {ns : List Nat}

private theorem Arrays.changed {g : Forest.Call}
    (live : Arrays ns a) (ord : g.Bounded ns.length) (fit : g.Fits ns 0)
    (small : Ty.u8.Fits x) : Arrays ns (g.changed 0 x a) := by
  have inside : 0+g.b.lo < (a g.b.root).length := by
    rw [live.len _ ord.2.1.1]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left fit.2.1.1 _) fit.2.1.2
  constructor
  · intro r lt
    unfold Forest.Call.changed
    split
    · exact List.length_set.trans (live.len _ lt)
    split
    · exact List.length_set.trans (live.len _ lt)
    exact live.len _ lt
  intro r lt
  unfold Forest.Call.changed
  split
  · apply (live.bytes r lt).set
    rw [List.getElem?_eq_getElem inside]
    exact live.bytes _ ord.2.1.1 _ (List.getElem_mem inside)
  split
  · exact (live.bytes r lt).set _ ⟨x,rfl,small⟩
  exact live.bytes _ lt

private def SafeCalls (ns : List Nat) (oracle : Heap.Oracle) (x : Int) (cursor : Nat)
    (a : Roots) (xs : Attempts) :=
  Within ns xs ∧ Arrays ns (effect oracle x xs cursor a)

private theorem tour_safe {visit : Grid.Visit}
    (live : Arrays ns a)
    (each : ∀ n < i, ∀ c b, Arrays ns b → SafeCalls ns oracle x c b (visit n c b)) :
    SafeCalls ns oracle x cursor a (Grid.tour oracle x visit i cursor a) := by
  induction i generalizing cursor a with
  | zero => exact ⟨by simp [Grid.tour,Within],live⟩
  | succ i ih =>
    obtain ⟨start,state⟩ := each i (by omega) cursor a live
    obtain ⟨tail,final⟩ := ih (cursor := cursor+(visit i cursor a).length) state
      (fun n lt => each n (by omega))
    rw [Grid.tour,SafeCalls,Forest.effect_append]
    refine ⟨?_,final⟩
    intro u mem
    rcases List.mem_append.mp mem with left | right
    · exact start u left
    exact tail u right

private theorem traverse_safe (bounded : q.Bounded) (small : Ty.u8.Fits x)
    (pre : i ≤ q.l) (pre' : j ≤ q.m) (safe : q.Accept sum last ls) (live : Arrays q.sizes a) :
    SafeCalls q.sizes oracle x cursor a (q.traverse oracle x i j ls sum last cursor a) := by
  induction ls generalizing sum last cursor a with
  | nil =>
    rw [Shape.Accept] at safe
    have fit := (safe a live.len live.bytes).2
    obtain ⟨tiny,_,_,_,_,_,yes,no,_⟩ := bounded
    have ord : (q.pick last sum a).Bounded q.sizes.length := by unfold Shape.pick; split <;> assumption
    obtain ⟨bounds,ends⟩ := Grid.Call.specialize tiny ord fit
    rw [Shape.traverse,SafeCalls,effect,effect]
    refine ⟨?_,?_⟩
    · intro u mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨bounds,ends⟩
    split
    · exact live.changed bounds ends small
    exact live
  | cons l ls ih =>
    rw [Shape.Accept] at safe
    rw [Shape.traverse]
    apply tour_safe live
    intro k lt c b current
    have cap := Nat.le_trans (l.seed_le pre pre') safe.1
    exact ih (safe.2 k (Nat.lt_of_lt_of_le lt cap)).2 current

theorem Shape.within {s : Frame} (bounded : q.Bounded) (safe : q.Safe)
    (pre : i ≤ q.l) (pre' : j ≤ q.m) (base : Forest.State q.sizes s a) (small : Ty.u8.Fits x) :
    Within q.sizes (q.schedule oracle x i j cursor a) :=
  (traverse_safe (oracle := oracle) (cursor := cursor) bounded small pre pre' safe
    (a := a) ⟨base.len,base.typed⟩).1

theorem Shape.untouched (root : r < q.sizes.length) (off : r ∉ q.cuts) :
    effect oracle x (q.schedule oracle x i j cursor a) cursor a r = a r := by
  have free : (q.yes.writes r || q.no.writes r) = false := by
    cases h : q.yes.writes r || q.no.writes r
    · rfl
    exact False.elim (off (mem_cuts.mpr ⟨root,h⟩))
  simp only [Grid.Call.writes,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at free
  have keep : ∀ u ∈ q.schedule oracle x i j cursor a, r ≠ u.2.a.root ∧ r ≠ u.2.c.root := by
    unfold schedule
    generalize q.layers = layers
    suffices ∀ sum last, ∀ u ∈ q.traverse oracle x i j layers sum last cursor a,
        r ≠ u.2.a.root ∧ r ≠ u.2.c.root from this 0 0
    induction layers generalizing cursor a with
    | nil =>
      intro sum last u mem
      obtain rfl := List.mem_singleton.mp mem
      unfold pick
      split
      · exact ⟨Ne.symm free.1.1,Ne.symm free.1.2⟩
      exact ⟨Ne.symm free.2.1,Ne.symm free.2.2⟩
    | cons l ls ih =>
      intro sum last
      rw [traverse]
      exact Grid.tour_all (fun _ _ _ _ => ih _ _)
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

end Makoto.S1.Weighted
