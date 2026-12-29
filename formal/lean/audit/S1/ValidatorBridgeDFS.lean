import Init

/-! A model of the success path of makoto-validate's cycles check.
    Each invocation processes the remaining edges of one stack frame,
    then resumes its caller. The active path has color 1. A nonzero stamp
    denotes color 2 and records the order of the finish events. Each other
    vertex has color 0. A back edge ends the check at its first diagnostic.
    Skipping self edges and out-of-range indices agrees with cycles. -/
namespace Makoto.S1.ValidatorBridge
set_option autoImplicit false

abbrev Graph := List (List Nat)

def outgoing (g : Graph) (i : Nat) : List Nat :=
  (g.getD i []).filter (fun j => j != i)

def whiteOrDone (size : Nat) (path : List Nat) : Nat :=
  ((List.range size).filter fun n => !(path.contains n)).length

private theorem fewer (size i : Nat) (path : List Nat) (lt : i < size) (outside : i ∉ path) :
    whiteOrDone size (i::path) < whiteOrDone size path := by
  have less (xs : List Nat) :
      (xs.filter fun n => !((i::path).contains n)).length +
        (if i ∈ xs then 1 else 0) ≤ (xs.filter fun n => !(path.contains n)).length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      by_cases eq : i = x
      · subst x
        simp [outside] at ih ⊢
        split at ih <;> omega
      · by_cases h : x ∈ path <;> simp [h,eq,Ne.symm eq] at ih ⊢ <;> omega
  simpa [whiteOrDone,List.mem_range,lt] using less (List.range size)

structure Paint where
  clock : Nat
  stamp : Nat → Nat

def Paint.finish (s : Paint) (i : Nat) : Paint :=
  ⟨s.clock+1,fun j => if j = i then s.clock+1 else s.stamp j⟩

def initial : Paint := ⟨0,fun _ => 0⟩

/-- Root enumeration and a stack frame both scan a list. The list for a
    new frame already excludes its self edges. Recursion is well founded
    by the number of vertices off the path and the pending list length. -/
def sweep (g : Graph) (path : List Nat) (s : Paint) (pending : List Nat) : Option Paint :=
  match pending with
  | [] => some s
  | i :: rest =>
    if i ≥ g.length then sweep g path s rest
    else if s.stamp i ≠ 0 then sweep g path s rest
    else if i ∈ path then none
    else do
      let t ← sweep g (i::path) s (outgoing g i)
      sweep g path (t.finish i) rest
termination_by (whiteOrDone g.length path, pending.length)
decreasing_by
  all_goals first | exact Prod.Lex.right _ (by simp) | exact Prod.Lex.left _ _ (fewer _ _ _ (by omega) (by assumption))

def traverse (g : Graph) := sweep g [] initial (List.range g.length)

variable {g : Graph} {s t : Paint} {path xs : List Nat} {i : Nat}

def Lower (g : Graph) (level : Nat → Nat) : Prop :=
  ∀ i, i < g.length → ∀ j ∈ outgoing g i, level j < level i

private def Covered (g : Graph) (xs : List Nat) (s : Paint) : Prop :=
  ∀ i ∈ xs, i < g.length → 0 < s.stamp i

private structure Good (g : Graph) (path : List Nat) (s : Paint) : Prop where
  bounded : ∀ i, s.stamp i ≤ s.clock
  grey : ∀ i ∈ path, s.stamp i = 0
  black : ∀ i, 0 < s.stamp i → i < g.length
  closed : ∀ i, 0 < s.stamp i → ∀ j ∈ outgoing g i,
    (j < g.length → 0 < s.stamp j) ∧ s.stamp j < s.stamp i

private theorem Good.pop (ok : Good g (i::path) s) (lt : i < g.length) (new : i ∉ path)
    (done : Covered g (outgoing g i) s) : Good g path (s.finish i) := by
  have openAt := ok.grey i (by simp)
  refine ⟨?_,?_,?_,?_⟩
  · intro k
    simp only [Paint.finish]
    split <;> have := ok.bounded k <;> omega
  · intro k hk
    by_cases eq : k = i
    · subst k
      exact (new hk).elim
    simp [Paint.finish,eq,ok.grey k (List.mem_cons_of_mem _ hk)]
  · intro k hk
    by_cases eq : k = i
    · exact eq.symm ▸ lt
    apply ok.black k
    simpa [Paint.finish,eq] using hk
  · intro k hk j hj
    by_cases eq : k = i
    · subst k
      have ne : j ≠ i := by simpa using (List.mem_filter.mp hj).2
      simp only [Paint.finish,if_neg ne]
      exact ⟨done _ hj,Nat.lt_succ_of_le (ok.bounded _)⟩
    have prior := ok.closed k (by simpa [Paint.finish,eq] using hk) j hj
    have ne : j ≠ i := by
      intro ji
      subst j
      have := prior.1 lt
      omega
    simpa [Paint.finish,ne,eq] using prior

private theorem sound (ok : Good g path s) (run : sweep g path s xs = some t) :
    Good g path t ∧ (∀ j, 0 < s.stamp j → 0 < t.stamp j) ∧ Covered g xs t := by
  induction path,s,xs using sweep.induct g generalizing t with
  | case1 path s =>
    rw [sweep] at run
    cases run
    exact ⟨ok,fun _ h => h,by simp [Covered]⟩
  | case2 path s i rest beyond tail =>
    rw [sweep,if_pos beyond] at run
    obtain ⟨good,kept,done⟩ := tail ok run
    exact ⟨good,kept,by simpa [Covered,Nat.not_lt.mpr beyond] using done⟩
  | case3 path s i rest lt seen tail =>
    rw [sweep,if_neg lt,if_pos seen] at run
    obtain ⟨good,kept,done⟩ := tail ok run
    refine ⟨good,kept,?_⟩
    intro j hj h
    rcases List.mem_cons.mp hj with rfl|inside
    · exact kept _ (by omega)
    · exact done _ inside h
  | case4 path s i rest lt fresh cycle =>
    rw [sweep,if_neg lt,if_neg fresh,if_pos cycle] at run
    contradiction
  | case5 path s i rest lt fresh unvisited deep tail =>
    rw [sweep,if_neg lt,if_neg fresh,if_neg unvisited] at run
    obtain ⟨r,down,up⟩ := Option.bind_eq_some_iff.mp run
    have start : Good g (i::path) s := by
      refine {ok with grey := ?_}
      intro j hj
      rcases List.mem_cons.mp hj with rfl|inside
      · omega
      · exact ok.grey j inside
    obtain ⟨endRow,old,done⟩ := deep start down
    obtain ⟨good,new,restDone⟩ := tail r (endRow.pop (by omega) unvisited done) up
    refine ⟨good,?_,?_⟩
    · intro j hj
      apply new
      simp only [Paint.finish]
      split
      · omega
      · exact old j hj
    · intro j hj h
      rcases List.mem_cons.mp hj with rfl|inside
      · exact new _ (by simp [Paint.finish])
      · exact restDone _ inside h

theorem stamped (ok : traverse g = some s) (i : Nat) : 0 < s.stamp i ↔ i < g.length := by
  have base : Good g [] initial := by constructor <;> simp [initial]
  obtain ⟨good,_,all⟩ := sound base ok
  exact ⟨good.black i,fun hi => all _ (List.mem_range.mpr hi) hi⟩

theorem lower (ok : traverse g = some s) : Lower g s.stamp := by
  have base : Good g [] initial := by constructor <;> simp [initial]
  obtain ⟨good,_,all⟩ := sound base ok
  exact fun i hi j hj => (good.closed _ (all _ (List.mem_range.mpr hi) hi) j hj).2

/-- Nonempty walks only. The endpoints of each edge are present and
    different, so a closed walk witnesses a cycle of at least two edges. -/
inductive Walk (g : Graph) : Nat → Nat → Prop
  | edge {i j} (src : i < g.length) (dst : j < g.length)
      (step : j ∈ outgoing g i) : Walk g i j
  | append {i j k} (a : Walk g i j) (b : Walk g j k) : Walk g i k

def Cycle (g : Graph) : Prop := ∃ i, Walk g i i

theorem Walk.descends {i j : Nat} {level : Nat → Nat} (w : Walk g i j)
    (lt : Lower g level) : level j < level i := by
  induction w with
  | edge atI _ next => exact lt _ atI _ next
  | append _ _ ia ib => exact Nat.lt_trans ib ia

private theorem rejected (reach : ∀ i ∈ path, ∀ j ∈ xs, j < g.length → Walk g i j)
    (run : sweep g path s xs = none) : Cycle g := by
  induction path,s,xs using sweep.induct g with
  | case1 path s => rw [sweep] at run; contradiction
  | case2 path s i rest beyond tail =>
    rw [sweep,if_pos beyond] at run
    exact tail (fun j inside k stay => reach j inside k (List.mem_cons_of_mem _ stay)) run
  | case3 path s i rest lt seen tail =>
    rw [sweep,if_neg lt,if_pos seen] at run
    exact tail (fun j inside k stay => reach j inside k (List.mem_cons_of_mem _ stay)) run
  | case4 path s i rest lt _ cycle =>
    exact ⟨i,reach i cycle i (by simp) (by omega)⟩
  | case5 path s i rest lt fresh unvisited deep tail =>
    rw [sweep,if_neg lt,if_neg fresh,if_neg unvisited] at run
    cases branch : sweep g (i::path) s (outgoing g i) with
    | none =>
      apply deep _ branch
      intro j inside k step valid
      have w := Walk.edge (g := g) (i := i) (by omega) valid step
      rcases List.mem_cons.mp inside with rfl|ancestor
      · exact w
      · exact .append (reach _ ancestor _ (by simp) (by omega)) w
    | some t =>
      rw [branch] at run
      exact tail t (fun j inside k stay => reach j inside k (List.mem_cons_of_mem _ stay)) run

/-- This traversal rejects exactly graphs containing a closed walk.
    No depth, fuel, ordering of the input, or edge-count bound is assumed. -/
theorem cycle_iff : traverse g = none ↔ Cycle g := by
  constructor
  · exact fun run => rejected (path := []) (by simp) run
  · rintro ⟨i,w⟩
    cases h : traverse g with
    | none => rfl
    | some t => exact (Nat.lt_irrefl _ (w.descends (lower h))).elim

theorem order_iff : (traverse g).isSome = true ↔ ∃ level, Lower g level := by
  constructor
  · intro pass
    obtain ⟨t,run⟩ := Option.isSome_iff_exists.mp pass
    exact ⟨t.stamp,lower run⟩
  · rintro ⟨level,lt⟩
    cases run : traverse g with
    | some _ => rfl
    | none =>
      obtain ⟨i,w⟩ := cycle_iff.mp run
      exact (Nat.lt_irrefl _ (w.descends lt)).elim

#print axioms stamped
#print axioms lower
#print axioms cycle_iff
#print axioms order_iff

end Makoto.S1.ValidatorBridge
