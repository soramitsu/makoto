import WeightedRunLevels
import GridRun

/-! Completion, exact draw count and per-byte provenance for arbitrary
depth. Every counter uses one of the two incoming usize parameters,
so fuel above their maximum suffices independently of the depth. -/
namespace Makoto.S1.Weighted
open Forest (Roots State Bytes Delta effect Provenance trace)
open Grid (Ready Complete Vacant)

variable {q : Shape} {s : Frame} {a : Roots} {i j cursor : Nat} {x : Int} {oracle : Heap.Oracle}

theorem Shape.complete (bounded : q.Bounded) (safe : q.Safe)
    (ready : Ready q.sizes s a x q.gap)
    (outer : s q.sizes.length = some (.num .usize i))
    (inner : s (q.sizes.length+2) = some (.num .usize j)) (small : Ty.u8.Fits x)
    (pre : i ≤ q.l) (pre' : j ≤ q.m) :
    Complete q.sizes oracle x (q.sizes.length+3) (max i j)
      (q.run oracle) (q.schedule oracle x i j cursor a) s cursor a q.gap := by
  let r := q.sizes.length
  let t := setSlot s (r+3) (some (.num .usize 0))
  have init : Delta r (r+3) (r+4) s t := Delta.slot s _ (by omega) (by omega)
  have current := ready.transfer (ready.base.slot _ (by omega)) init
    (by omega) (by unfold gap; intros; omega)
  obtain ⟨out,run,stored,final⟩ := levels_ok (oracle := oracle) (cursor := cursor) (d := 0)
    bounded safe bounded.2.2.2.2.1 (by simp) current ((init.off _ (by omega) (by omega)).trans outer)
    ((init.off _ (by omega) (by omega)).trans inner) (if_pos rfl) (by intro; omega)
    small pre pre'
  refine ⟨out,?_,stored,(init.widen (by omega) (by omega)).trans
    (final.widen (by omega) (by omega))⟩
  intro fuel enough
  exact run fuel (Nat.lt_of_le_of_lt (budget_le i j _) enough)

def Shape.Correct (q : Shape) :=
  ∀ (oracle : Heap.Oracle) (cursor : Nat) (s : Frame) (a : Roots) (i j : Nat) (x : Int),
    State q.sizes s a → s q.sizes.length = some (.num .usize i) →
    s (q.sizes.length+1) = some (.num .u8 x) → s (q.sizes.length+2) = some (.num .usize j) →
    Ty.u8.Fits x → Vacant s q.sizes.length q.gap → i ≤ q.l → j ≤ q.m →
    let xs := q.schedule oracle x i j cursor a
    Complete q.sizes oracle x (q.sizes.length+3) (max i j) (q.run oracle) xs s cursor a q.gap ∧
      xs.length = draws i j q.layers ∧ Provenance xs oracle cursor x a (effect oracle x xs cursor a)

theorem Shape.correct (bounded : q.Bounded) (safe : q.Safe) : q.Correct := by
  intro oracle cursor s a i j x base outer arg inner small free pre pre'
  have reads (r d : Nat) :
      (effect oracle x (q.schedule oracle x i j cursor a) cursor a r)[d]? =
      (trace oracle (q.schedule oracle x i j cursor a) cursor (.cell r d)).get a x :=
    Forest.trace_get (within bounded safe pre pre' base small) base.len (.cell r d)
  refine ⟨complete bounded safe ⟨base,arg,free⟩ outer inner small pre pre',
    schedule_length,reads,?_,?_⟩
  · intro r d off
    rw [reads,Forest.trace_off off]
    rfl
  · intro r d draw src
    obtain ⟨lo,hi,yes⟩ := Forest.trace_box src
    exact ⟨lo,hi,yes,(reads r d).trans (by rw [src]; rfl)⟩

theorem Shape.Correct.initial (ok : q.Correct)
    (len : ∀ r, r < q.sizes.length → (a r).length = Forest.size q.sizes r)
    (bytes : ∀ r, r < q.sizes.length → Bytes (a r)) (small : Ty.u8.Fits x)
    (pre : i ≤ q.l) (pre' : j ≤ q.m) :
    let xs := q.schedule oracle x i j cursor a
    let b := effect oracle x xs cursor a
    ∃ t, (∀ fuel, max i j < fuel → q.run oracle fuel (Grid.initial q.sizes.length a i x j) cursor =
        some (t,cursor+draws i j q.layers)) ∧ State q.sizes t b ∧ Provenance xs oracle cursor x a b ∧
      Vacant t q.sizes.length q.gap ∧
      ∀ d, q.sizes.length+2 < d → t d = none ∨ ∃ v : Scalar, t d = some (.scalar v) := by
  let r := q.sizes.length
  let s := Grid.initial r a i x j
  have base : State q.sizes s a :=
    ⟨fun _ lt => (slot_frame _ _ (by omega)).trans (if_pos lt),len,bytes⟩
  have clear (d : Nat) (late : r+2 < d) : s d = none :=
    (slot_frame _ _ (by omega)).trans (Forest.initial_free _ _ _ (by omega))
  have free : Vacant s r q.gap := by
    unfold gap
    exact fun _ pos => ⟨clear _ (by omega),clear _ (by omega)⟩
  have outer : s r = some (.num .usize i) :=
    (slot_frame _ _ (by omega)).trans (Forest.initial_count r a i x)
  have arg : s (r+1) = some (.num .u8 x) :=
    (slot_frame _ _ (by omega)).trans (Forest.initial_arg r a i x)
  obtain ⟨⟨t,run,final,frame⟩,count,src⟩ :=
    ok oracle cursor s a i j x base outer arg (if_pos rfl) small free pre pre'
  rw [count] at run
  refine ⟨t,run,final.base,src,final.free,?_⟩
  intro d late
  rcases frame.scalar d (by omega) with same | scalar
  · exact .inl (same.trans (clear d late))
  exact .inr scalar

end Makoto.S1.Weighted
