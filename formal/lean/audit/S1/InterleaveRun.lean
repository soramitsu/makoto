import InterleaveRunBlock

/-! The static schedule includes every completed allocation attempt.
The source of each result byte depends on the actual successful draws.
A caller can start with any compatible arrays and vacant owning slots. -/
namespace Makoto.S1.Interleave
open Forest (Roots Bytes State Provenance effect trace)

variable {q : Shape} {s : Frame} {a : Roots} {i j scale cursor : Nat} {x : Int}
  {oracle : Heap.Oracle}

def Shape.Correct (q : Shape) :=
  ∀ (oracle : Heap.Oracle) (cursor : Nat) (s : Frame) (a : Roots) (i j scale : Nat) (x : Int),
    State q.sizes s a → Params q.sizes.length s i x j scale → Ty.u8.Fits x →
    Code.Free s (q.sizes.length+4) q.code → i ≤ q.l → j ≤ q.m → scale ≤ q.maxScale →
    let xs := q.schedule i j scale
    Complete q.sizes oracle x q.code (q.sizes.length+4) (q.sizes.length+4) (max i j)
      (q.run oracle) xs s cursor a ∧ xs.length = q.code.draws i j ∧
      Provenance xs oracle cursor x a (effect oracle x xs cursor a)

theorem Shape.correct (bounded : q.Bounded) (safe : q.Safe) : q.Correct := by
  intro oracle cursor s a i j scale x base ps small free pre pre' factor
  have reads (r d : Nat) :
      (effect oracle x (q.schedule i j scale) cursor a r)[d]? =
      (trace oracle (q.schedule i j scale) cursor (.cell r d)).get a x :=
    Forest.trace_get (within bounded safe pre pre' factor) base.len (.cell r d)
  refine ⟨Code.run_ok 0 oracle cursor bounded pre pre' factor small bounded.2.2.2.2.1 safe
    base ps ps.first pre (by omega) (by omega) (by omega) free,schedule_length,reads,?_,?_⟩
  · intro r d off
    rw [reads,Forest.trace_off off]
    rfl
  · intro r d draw src
    obtain ⟨lo,hi,yes⟩ := Forest.trace_box src
    exact ⟨lo,hi,yes,(reads r d).trans (by rw [src]; rfl)⟩

def initial (n : Nat) (a : Roots) (i : Nat) (x : Int) (j scale : Nat) : Frame :=
  setSlot (setSlot (Forest.initial n a i x) (n+2) (some (.num .usize j)))
    (n+3) (some (.num .usize scale))

theorem Shape.Correct.initial (ok : q.Correct)
    (len : ∀ r, r < q.sizes.length → (a r).length = Forest.size q.sizes r)
    (bytes : ∀ r, r < q.sizes.length → Bytes (a r)) (small : Ty.u8.Fits x)
    (pre : i ≤ q.l) (pre' : j ≤ q.m) (factor : scale ≤ q.maxScale) :
    let xs := q.schedule i j scale
    let b := effect oracle x xs cursor a
    ∃ t, (∀ fuel, max i j < fuel → q.run oracle fuel (initial q.sizes.length a i x j scale) cursor =
        some (t,cursor+xs.length)) ∧ State q.sizes t b ∧ Provenance xs oracle cursor x a b ∧
      Code.Free t (q.sizes.length+4) q.code ∧
      ∀ d, q.sizes.length+3 < d → t d = none ∨ ∃ v : Scalar, t d = some (.scalar v) := by
  let n := q.sizes.length
  let s := Interleave.initial n a i x j scale
  have base : State q.sizes (Forest.initial n a i x) a := ⟨fun _ lt => if_pos lt,len,bytes⟩
  have state : State q.sizes s a := (base.slot _ (by omega)).slot _ (by omega)
  have low (d : Nat) (early : d < n+2) : s d = Forest.initial n a i x d :=
    (slot_frame _ _ (by omega)).trans (slot_frame _ _ (by omega))
  have ps : Params n s i x j scale :=
    ⟨(low n (by omega)).trans (Forest.initial_count n a i x),
      (low (n+1) (by omega)).trans (Forest.initial_arg n a i x),
      (slot_frame _ _ (by omega)).trans (if_pos rfl),if_pos rfl⟩
  have clear (d : Nat) (late : n+3 < d) : s d = none :=
    (slot_frame _ _ (by omega)).trans ((slot_frame _ _ (by omega)).trans
      (Forest.initial_free _ _ _ (by omega)))
  obtain ⟨⟨t,run,final,vacant,frame⟩,_,src⟩ := ok oracle cursor s a i j scale x state ps small
    (Code.Free.of_empty fun d _ => clear d (by omega)) pre pre' factor
  refine ⟨t,run,final,src,vacant,?_⟩
  intro d late
  rcases frame.scalar d (by omega) with same | scalar
  · exact .inl (same.trans (clear d late))
  exact .inr scalar

end Makoto.S1.Interleave
