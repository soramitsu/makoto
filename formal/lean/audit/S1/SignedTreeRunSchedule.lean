import SignedTreeRunStep

/-! Each loop chooses one of the two run-time counts. Descending
overwrites just the new counter, retaining all enclosing values.
The innermost visit evaluates its own six endpoints at that point. -/
namespace Makoto.S1.SignedTree
open Forest (Roots Attempts Within)
open Grid (tour)

def setCount (ns : Nat → Nat) (d n i : Nat) := if i = d then n else ns i

def Shape.visits (q : Shape) (oracle : Heap.Oracle) (x : Int)
    (i j : Nat) (c : Nat → Int) : List Bool → Nat → (Nat → Nat) → Nat → Roots → Attempts
  | [],_,ns,_,_ => [(0,(q.values ns c).call)]
  | b::bs,d,ns,cur,a =>
    tour oracle x (fun n => q.visits oracle x i j c bs (d+1) (setCount ns d n))
      (seed b i j) cur a

def repetitions (i j : Nat) : List Bool → Nat
  | [] => 1
  | b::bs => seed b i j * repetitions i j bs

def Shape.schedule (q : Shape) (oracle : Heap.Oracle) (x : Int) (i j : Nat) (c : Nat → Int) :=
  q.visits oracle x i j c q.loops 0 (fun _ => 0)

structure Context (q : Shape) (bs : List Bool) (d : Nat) (ns : Nat → Nat) : Prop where
  levels : d + bs.length = q.loops.length
  rest : q.loops.drop d = bs
  counted : ∀ k, k < d → ∀ h : k < q.loops.length, ns k < seed q.loops[k] q.u q.v

variable {q : Shape} {bs : List Bool} {b : Bool} {d n i j cursor : Nat}
  {ns : Nat → Nat} {c : Nat → Int} {a : Roots} {oracle : Heap.Oracle} {x : Int}

theorem Context.begin (q : Shape) : Context q q.loops 0 (fun _ => 0) :=
  ⟨Nat.zero_add _,List.drop_zero,by simp⟩

theorem Context.endCounts (ctx : Context q [] d ns) : q.Counts ns := by
  have len : d = q.loops.length := ctx.levels
  exact fun k h => ctx.counted k (by omega) h

theorem seed_le (b : Bool) (h : i ≤ q.u) (k : j ≤ q.v) : seed b i j ≤ seed b q.u q.v := by
  cases b <;> assumption

theorem Context.descend (ctx : Context q (b::bs) d ns) (lt : n < seed b q.u q.v) :
    Context q bs (d+1) (setCount ns d n) := by
  have length := ctx.levels
  rw [List.length_cons] at length
  refine ⟨by omega,?_,?_⟩
  · rw [← List.drop_drop,ctx.rest]
    rfl
  intro k hk mem
  by_cases eq : k = d
  · subst k
    have same : q.loops[d]? = some b := by
      have head := congrArg (fun xs => xs[0]?) ctx.rest
      simpa using head
    rw [List.getElem?_eq_getElem mem] at same
    simpa only [setCount,if_true,Option.some.inj same] using lt
  rw [setCount,if_neg eq]
  exact ctx.counted k (by omega) mem

theorem visits_length :
    (q.visits oracle x i j c bs d ns cursor a).length = repetitions i j bs := by
  induction bs generalizing ns d cursor a with
  | nil => rfl
  | cons b bs ih =>
    rw [Shape.visits,repetitions]
    exact Grid.tour_length _ (fun _ _ _ => ih)

theorem schedule_length :
    (q.schedule oracle x i j c cursor a).length = repetitions i j q.loops := visits_length

theorem visits_source (ctx : Context q bs d ns) (lo : i ≤ q.u) (hi : j ≤ q.v) :
    ∀ u ∈ q.visits oracle x i j c bs d ns cursor a,
      ∃ ks, q.Counts ks ∧ u = (0,(q.values ks c).call) := by
  induction bs generalizing ns d cursor a with
  | nil =>
    intro u mem
    exact ⟨ns,ctx.endCounts,List.mem_singleton.mp mem⟩
  | cons b bs ih =>
    rw [Shape.visits]
    apply Grid.tour_all
    intro n lt cur arr
    exact ih (ctx.descend (Nat.lt_of_lt_of_le lt (seed_le b lo hi)))

theorem within (safe : q.Safe) (lo : i ≤ q.u) (hi : j ≤ q.v) (inp : q.Input c) :
    Within q.sizes (q.schedule oracle x i j c cursor a) := by
  intro u mem
  obtain ⟨ks,counts,rfl⟩ := visits_source (Context.begin q) lo hi u mem
  exact (safe ks c counts inp).2.2

end Makoto.S1.SignedTree
