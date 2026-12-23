import SignedTreeRunSchedule

/-! Induction on the remaining loop levels. The frame bound for a
nested call preserves the outer counters and the signed parameters.
The two original seeds are copied at every restart. -/
namespace Makoto.S1.SignedTree
open Forest (Roots Delta Action State effect Provenance trace)
open Grid (Ready BodyOK Complete)

def Shape.executeAt (q : Shape) (act : Action) : List Bool → Nat → Nat → Action
  | [],_,_ => q.body act
  | b::bs,d,fuel =>
    Grid.start (5*d) (if b then 5 else 3) (q.base+3*d)
      (q.executeAt act bs (d+1) fuel) fuel

def run (q : Shape) (oracle : Heap.Oracle) :=
  q.executeAt (q.attempt oracle) q.loops 0

structure Inputs (q : Shape) (s : Frame) (i j : Nat) (c : Nat → Int) : Prop where
  left : s 3 = some (.num .usize i)
  right : s 5 = some (.num .usize j)
  args : Args q s c

def ActiveCounters (q : Shape) (s : Frame) (d : Nat) (ns : Nat → Nat) :=
  ∀ k < d, s (q.base+3*k) = some (.num .usize (ns k))

variable {q : Shape} {s t : Frame} {a : Roots} {x : Int} {bs : List Bool}
  {i j d cursor n last : Nat} {ns : Nat → Nat} {c : Nat → Int} {oracle : Heap.Oracle}

theorem Inputs.keep (h : Inputs q s i j c) (step : Delta q.sizes.length (q.base+3*d) last s t) :
    Inputs q t i j c := by
  have len : q.sizes.length = 3 := rfl
  have low := q.layout_bounds.1
  refine ⟨(step.off _ (by omega) (by omega)).trans h.left,
    (step.off _ (by omega) (by omega)).trans h.right,?_⟩
  intro k lt
  exact (step.off _ (by omega) (.inl (by unfold Shape.base; omega))).trans (h.args k lt)

theorem ActiveCounters.push (old : ActiveCounters q s d ns)
    (step : Delta q.sizes.length (q.base+3*d) last s t)
    (count : t (q.base+3*d) = some (.num .usize n)) : ActiveCounters q t (d+1) (setCount ns d n) := by
  intro k lt
  by_cases eq : k = d
  · subst k
    simpa only [setCount,if_true] using count
  have len : q.sizes.length = 3 := rfl
  have low := q.layout_bounds.1
  rw [setCount,if_neg eq]
  exact (step.off _ (by omega) (.inl (by omega))).trans (old k (by omega))

set_option maxHeartbeats 1200000 in
theorem execute_ok (bound : q.Bounded) (safe : q.Safe) (lo : i ≤ q.u) (hi : j ≤ q.v)
    (inp : q.Input c) (small : Ty.u8.Fits x) (ctx : Context q bs d ns)
    (ready : Ready q.sizes s a x q.gap) (params : Inputs q s i j c) (old : ActiveCounters q s d ns) :
    Complete q.sizes oracle x (q.base+3*d) (max i j)
      (q.executeAt (q.attempt oracle) bs d)
      (q.visits oracle x i j c bs d ns cursor a) s cursor a q.gap := by
  induction bs generalizing d ns cursor a s with
  | nil =>
    have len : d = q.loops.length := ctx.levels
    subst d
    obtain ⟨t,finished,result,frame⟩ := body_ok (oracle := oracle) (cursor := cursor)
      bound safe ctx.endCounts inp small ready params.args old
    exact ⟨t,fun fuel room => finished fuel (by omega),result,frame⟩
  | cons b bs ih =>
    let visit := fun n => q.visits oracle x i j c bs (d+1) (setCount ns d n)
    let body := q.executeAt (q.attempt oracle) bs (d+1)
    have each : BodyOK q.sizes oracle x (q.base+3*d) (seed b i j) (max i j)
        body visit s q.gap := by
      intro n lt t cur arr st delta count
      have next := ctx.descend (Nat.lt_of_lt_of_le lt (seed_le b lo hi))
      rw [show q.base+3*d+3 = q.base+3*(d+1) by omega]
      exact ih next st (params.keep delta) (old.push delta count)
    have idx : s (if b then 5 else 3) = some (.num .usize (seed b i j)) := by
      cases b
      · exact params.left
      exact params.right
    have lower : q.sizes.length+1 < q.base+3*d := by
      have := q.layout_bounds.1
      change 3+1 < _
      omega
    have higher : q.base+3*d+3 ≤ q.sizes.length+q.gap := by
      rw [q.owners]
      have len := ctx.levels
      rw [List.length_cons] at len
      have := q.layout_bounds
      unfold Shape.start at this
      omega
    have enough : seed b i j ≤ max i j := by unfold seed; split <;> omega
    have limit : seed b i j < 2^64 := by
      cases b
      · exact Nat.lt_of_le_of_lt lo bound.2.2.2.1
      exact Nat.lt_of_le_of_lt hi bound.2.2.2.2.1
    have result := Grid.start_ok (5*d) cursor ready idx lower higher limit each
    rw [Nat.max_eq_right enough] at result
    simp only [Shape.executeAt,Shape.visits]
    exact result

def initialFrame (q : Shape) (a : Roots) (i : Nat) (x : Int) (j : Nat) (c : Nat → Int) : Frame := fun r =>
  if r < 3 then some (.array (a r)) else if r = 3 then some (.num .usize i)
  else if r = 4 then some (.num .u8 x) else if r = 5 then some (.num .usize j)
  else if r < q.base then some (.num .i64 (c (r-6))) else none

def CorrectRun (q : Shape) (execute : Heap.Oracle → Nat → Action) :=
  ∀ (oracle : Heap.Oracle) (cursor : Nat) (a : Roots) (i j : Nat) (x : Int) (c : Nat → Int),
    (∀ r, r < 3 → (a r).length = Forest.size q.sizes r) →
    (∀ r, r < 3 → Forest.Bytes (a r)) → Ty.u8.Fits x → i ≤ q.u → j ≤ q.v → q.Input c →
    let xs := q.schedule oracle x i j c cursor a
    let out := effect oracle x xs cursor a
    ∃ t, (∀ fuel, max i j < fuel → execute oracle fuel (initialFrame q a i x j c) cursor =
      some (t,cursor + repetitions i j q.loops)) ∧
      State q.sizes t out ∧ Provenance xs oracle cursor x a out ∧
      t q.dst = none ∧ t (q.dst+1) = none ∧
      ∀ r, q.base ≤ r → t r = none ∨ ∃ v : Scalar, t r = some (.scalar v)

def Shape.Correct (q : Shape) := CorrectRun q (run q)

theorem Shape.correct (b : q.Bounded) (safe : q.Safe) : q.Correct := by
  intro oracle cursor a i j x c len typed small lo hi inp
  let s := initialFrame q a i x j c
  have layout := q.layout_bounds
  have params : Inputs q s i j c := by
    refine ⟨rfl,rfl,?_⟩
    intro k lt
    simp [s,initialFrame,Shape.base,lt,show ¬6+k < 3 by omega,show 6+k ≠ 3 by omega,
      show 6+k ≠ 4 by omega,show 6+k ≠ 5 by omega]
  have free (r : Nat) (far : q.base ≤ r) : s r = none := by
    simp [s,initialFrame,show ¬r < 3 by omega,show r ≠ 3 by omega,show r ≠ 4 by omega,
      show r ≠ 5 by omega,show ¬r < q.base by omega]
  have ready : Ready q.sizes s a x q.gap := by
    refine ⟨⟨fun _ lt => if_pos lt,len,typed⟩,rfl,?_⟩
    intro r loc
    rw [q.owners] at loc
    exact ⟨free _ (by omega),free _ (by omega)⟩
  obtain ⟨t,done,result,frame⟩ := execute_ok (oracle := oracle) (cursor := cursor)
    b safe lo hi inp small (Context.begin q) ready params (by simp [ActiveCounters])
  change ∀ fuel, max i j < fuel → run q oracle fuel s cursor =
    some (t,cursor+(q.schedule oracle x i j c cursor a).length) at done
  rw [schedule_length] at done
  have empty := result.free q.dst (.inl q.owners.symm)
  let xs := q.schedule oracle x i j c cursor a
  have reads (r j : Nat) : (effect oracle x xs cursor a r)[j]? =
      (trace oracle xs cursor (.cell r j)).get a x :=
    Forest.trace_get (within safe lo hi inp) len (.cell r j)
  refine ⟨t,done,result.base,⟨reads,?_,?_⟩,empty.1,empty.2,?_⟩
  · intro r k off
    rw [reads,Forest.trace_off off]
    rfl
  · intro r k draw src
    obtain ⟨low,high,yes⟩ := Forest.trace_box src
    exact ⟨low,high,yes,(reads r k).trans (by rw [src]; rfl)⟩
  intro r far
  rcases frame.scalar r (show 3 ≤ r by omega) with same | scalar
  · exact .inl (same.trans (free r far))
  exact .inr scalar

end Makoto.S1.SignedTree
