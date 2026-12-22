import BlendRunBlock

/-! On compatible input, the same final frame is reached for every
sufficient fuel bound. Each final byte comes from an original cell or
a granted box along the schedule chosen using the signed indices. -/
namespace Makoto.S1.Blend
open Forest (Roots Bytes State Provenance effect trace)

variable {q : Shape} {a : Roots} {i j cursor : Nat} {x : Int} {cs : Nat → Int}
  {oracle : Heap.Oracle}

def Shape.Correct (q : Shape) :=
  ∀ (oracle : Heap.Oracle) (cursor : Nat) (s : Frame) (a : Roots) (i j : Nat)
      (x : Int) (cs : Nat → Int),
    State q.sizes s a → Params q.sizes.length q.factors.length s i x j cs → Ty.u8.Fits x →
    Code.Free s (q.sizes.length+3+q.factors.length) q.code →
    q.low ≤ i → i ≤ q.l → j ≤ q.m → q.Input cs →
    let xs := q.schedule oracle x i j cs cursor a
    let dst := q.sizes.length+3+q.factors.length
    Complete q.sizes oracle x q.code dst dst (max i j)
      (q.run oracle) xs s cursor a ∧ Provenance xs oracle cursor x a (effect oracle x xs cursor a)

theorem Shape.Guarded.correct (bounded : q.Bounded) (safe : q.Guarded) : q.Correct := by
  intro oracle cursor s a i j x cs base ps small free low pre pre' coeff
  have reads (r d : Nat) :
      (effect oracle x (q.schedule oracle x i j cs cursor a) cursor a r)[d]? =
      (trace oracle (q.schedule oracle x i j cs cursor a) cursor (.cell r d)).get a x :=
    Forest.trace_get (within bounded safe low pre pre' coeff) base.len (.cell r d)
  refine ⟨Code.run_ok 0 oracle cursor bounded pre pre' coeff small bounded.2.2.2.2.2.1
    (safe i (Band.mem_points.mpr ⟨low,pre⟩)) Seen.empty base ps ps.first (by omega) (by omega) (by omega) free,reads,?_,?_⟩
  · intro r d off
    rw [reads,Forest.trace_off off]
    rfl
  · intro r d draw src
    obtain ⟨lo,hi,yes⟩ := Forest.trace_box src
    exact ⟨lo,hi,yes,(reads r d).trans (by rw [src]; rfl)⟩

theorem Shape.correct (bounded : q.Bounded) (safe : q.Safe) : q.Correct :=
  Guarded.correct bounded safe.guarded

def initial (n nf : Nat) (a : Roots) (i : Nat) (x : Int) (j : Nat) (cs : Nat → Int) : Frame :=
  fun d =>
    if d < n+2 then Forest.initial n a i x d
    else if d = n+2 then some (.num .usize j)
    else if d < n+3+nf then some (.num .i64 (cs (d-(n+3))))
    else none

theorem Shape.Correct.initial (ok : q.Correct)
    (len : ∀ r, r < q.sizes.length → (a r).length = Forest.size q.sizes r)
    (bytes : ∀ r, r < q.sizes.length → Bytes (a r)) (small : Ty.u8.Fits x)
    (low : q.low ≤ i) (pre : i ≤ q.l) (pre' : j ≤ q.m) (coeff : q.Input cs) :
    let xs := q.schedule oracle x i j cs cursor a
    let b := effect oracle x xs cursor a
    let s := Blend.initial q.sizes.length q.factors.length a i x j cs
    let dst := q.sizes.length+3+q.factors.length
    ∃ t, (∀ fuel, max i j < fuel → q.run oracle fuel s cursor =
        some (t,cursor+xs.length)) ∧ State q.sizes t b ∧ Provenance xs oracle cursor x a b ∧
      Code.Free t dst q.code ∧
      ∀ d, dst ≤ d → t d = none ∨ ∃ v : Scalar, t d = some (.scalar v) := by
  let n := q.sizes.length
  let nf := q.factors.length
  let s := Blend.initial n nf a i x j cs
  have state : State q.sizes s a :=
    ⟨fun _ lt => (if_pos (by omega)).trans (if_pos lt),len,bytes⟩
  have ps : Params n nf s i x j cs := by
    refine ⟨(if_pos (by omega)).trans (Forest.initial_count n a i x),
      (if_pos (by omega)).trans (Forest.initial_arg n a i x),?_,?_⟩
    · simp [s,Blend.initial]
    intro f lt
    simp only [s,Blend.initial,if_neg (show ¬ n+3+f < n+2 by omega),
      if_neg (show n+3+f ≠ n+2 by omega),if_pos (show n+3+f < n+3+nf by omega),
      Nat.add_sub_cancel_left]
  have clear (d : Nat) (late : n+3+nf ≤ d) : s d = none := by
    simp [s,Blend.initial,show ¬ d < n+2 by omega,show d ≠ n+2 by omega,Nat.not_lt.mpr late]
  obtain ⟨⟨t,run,final,vacant,frame⟩,src⟩ := ok oracle cursor s a i j x cs state ps small
    (Code.Free.of_empty clear) low pre pre' coeff
  refine ⟨t,run,final,src,vacant,?_⟩
  intro d late
  rcases frame.scalar d (by omega) with same | scalar
  · exact .inl (same.trans (clear d late))
  exact .inr scalar

end Makoto.S1.Blend
