import NestRunCode
import GridRunSchedule

/-! A pure schedule for any list of layers. Each entry in the list
is the call selected on the arrays left by its predecessors. -/
namespace Makoto.S1.Nest
open Forest (Roots Attempts effect Within)

def Load.value (b : Load) (last sum : Nat) (a : Roots) : Int :=
  match (a b.root)[b.index.atPoint last sum]? with
  | some (.scalar (.num .u8 y)) => y
  | _ => 0

def pairValue (left right : Load) (gt : Bool) (last sum : Nat) (a : Roots) : Bool :=
  let y := left.value last sum a
  let z := right.value last sum a
  if gt then decide (y > z) else decide (y < z)

def Extra.combine (e : Extra) (take : Bool) (last sum : Nat) (a : Roots) : Bool :=
  if e.either then take || pairValue e.left e.right e.gt last sum a
  else take && pairValue e.left e.right e.gt last sum a

def Shape.takeYes (q : Shape) (last sum : Nat) (a : Roots) : Bool :=
  let take := pairValue q.left q.right q.gt last sum a
  match q.extra with
  | none => take
  | some e => e.combine take last sum a

def Shape.pick (q : Shape) (last sum : Nat) (a : Roots) : Grid.Call :=
  if q.takeYes last sum a then q.yes else q.no

def Shape.traverse (q : Shape) (oracle : Heap.Oracle) (x : Int) (i j : Nat) :
    List Layer → Nat → Nat → Nat → Roots → Attempts
  | [],sum,last,_,a => [(0,(q.pick last sum a).atPoint last sum)]
  | l::ls,sum,_,cursor,a =>
    Grid.tour oracle x (fun k => q.traverse oracle x i j ls (sum+k) k) (l.seed i j) cursor a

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

private theorem traverse_all {p : Nat × Forest.Call → Prop}
    (pre : i ≤ q.l) (pre' : j ≤ q.m) (safe : q.Accept sum last ls)
    (each : ∀ last sum, q.Fits last sum → ∀ b, p (0,(q.pick last sum b).atPoint last sum)) :
    ∀ u ∈ q.traverse oracle x i j ls sum last cursor a, p u := by
  induction ls generalizing sum last cursor a with
  | nil =>
    rw [Shape.Accept] at safe
    intro u mem
    obtain rfl := List.mem_singleton.mp mem
    exact each _ _ safe a
  | cons l ls ih =>
    rw [Shape.Accept] at safe
    rw [Shape.traverse]
    apply Grid.tour_all
    intro k lt c b
    have cap := Nat.le_trans (l.seed_le pre pre') safe.1
    exact ih (safe.2 k (Nat.lt_of_lt_of_le lt cap)).2

theorem Shape.within (bounded : q.Bounded) (safe : q.Safe) (pre : i ≤ q.l) (pre' : j ≤ q.m) :
    Within q.sizes (q.schedule oracle x i j cursor a) := by
  obtain ⟨tiny,_,_,_,_,_,_,_,yes,no,_⟩ := bounded
  refine traverse_all (p := fun u => u.2.Bounded q.sizes.length ∧ u.2.Fits q.sizes u.1) pre pre' safe ?_
  intro last sum pair b
  unfold pick
  split
  · exact Grid.Call.specialize tiny yes pair.2.2.1
  exact Grid.Call.specialize tiny no pair.2.2.2.1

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

end Makoto.S1.Nest
