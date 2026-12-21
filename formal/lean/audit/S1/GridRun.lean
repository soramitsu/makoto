import GridRunCountdown

/-! Exact results of nested traversal. The inner induction sees the
outer counter left in place and the caller's original j. The attempt
list records which helper ran at each point, with absolute endpoints. -/
namespace Makoto.S1.Grid
open Forest (Roots State Bytes Action effect Provenance trace)

variable {q : Shape} {s : Frame} {a : Roots} {i j cursor : Nat} {x : Int} {oracle : Heap.Oracle}

theorem Shape.complete (bounded : q.Bounded) (safe : q.Safe) (ready : Ready q.sizes s a x)
    (outer : s q.sizes.length = some (.num .usize i))
    (inner : s (q.sizes.length+2) = some (.num .usize j)) (small : Ty.u8.Fits x)
    (pre : i ≤ q.l) (pre' : j ≤ q.m) :
    Complete q.sizes oracle x (q.sizes.length+3) (max i j)
      (q.run oracle) (q.schedule oracle x i j cursor a) s cursor a := by
  let r := q.sizes.length
  let act := q.branch (q.yes.step oracle r (r+13) 15) (q.no.step oracle r (r+27) 27)
  let rowBody := fun fuel => start 5 (r+2) (r+6) act fuel
  refine start_ok (dst := r+3) (body := rowBody) (visit := q.row oracle x j)
    0 cursor ready outer (by omega) (by omega) (Nat.lt_of_le_of_lt pre bounded.2.1) ?_
  intro n lt t c b ok d count
  have nt := Nat.lt_of_lt_of_le lt (Nat.le_trans pre safe.1)
  have bound := Nat.le_trans pre' (safe.2.1 (by omega))
  have reset := (d.off (r+2) (by omega) (by omega)).trans inner
  have each : BodyOK q.sizes oracle x (r+6) j 0 (fun _ => act) (q.visit n) t := by
    intro k low u e f current frame value
    have idx : Counters u r n k := ⟨(frame.off _ (by omega) (by omega)).trans count,value⟩
    exact branch_ok bounded (safe.2.2 n nt k (Nat.lt_of_lt_of_le low bound)) current idx small
  have rowDone := start_ok 5 c ok reset (by omega) (by omega)
    (Nat.lt_of_le_of_lt pre' bounded.2.2.1) each
  rw [Nat.max_zero] at rowDone
  exact rowDone

def Shape.Correct (q : Shape) :=
  ∀ (oracle : Heap.Oracle) (cursor : Nat) (s : Frame) (a : Roots) (i j : Nat) (x : Int),
    State q.sizes s a → s q.sizes.length = some (.num .usize i) →
    s (q.sizes.length+1) = some (.num .u8 x) → s (q.sizes.length+2) = some (.num .usize j) →
    Ty.u8.Fits x → Vacant s q.sizes.length → i ≤ q.l → j ≤ q.m →
    let xs := q.schedule oracle x i j cursor a
    Complete q.sizes oracle x (q.sizes.length+3) (max i j) (q.run oracle) xs s cursor a ∧
      xs.length = i*j ∧ Provenance xs oracle cursor x a (effect oracle x xs cursor a)

theorem Shape.correct (bounded : q.Bounded) (safe : q.Safe) : q.Correct := by
  intro oracle cursor s a i j x base outer arg inner small free pre pre'
  have reads (r d : Nat) :
      (effect oracle x (q.schedule oracle x i j cursor a) cursor a r)[d]? =
      (trace oracle (q.schedule oracle x i j cursor a) cursor (.cell r d)).get a x :=
    Forest.trace_get (within bounded safe pre pre') base.len (.cell r d)
  refine ⟨complete bounded safe ⟨base,arg,free⟩ outer inner small pre pre',
    schedule_length,reads,?_,?_⟩
  · intro r d off
    rw [reads,Forest.trace_off off]
    rfl
  · intro r d draw src
    obtain ⟨lo,hi,yes⟩ := Forest.trace_box src
    exact ⟨lo,hi,yes,(reads r d).trans (by rw [src]; rfl)⟩

def initial (r : Nat) (a : Roots) (i : Nat) (x : Int) (j : Nat) : Frame :=
  setSlot (Forest.initial r a i x) (r+2) (some (.num .usize j))

theorem Shape.Correct.initial (ok : q.Correct)
    (len : ∀ r, r < q.sizes.length → (a r).length = Forest.size q.sizes r)
    (bytes : ∀ r, r < q.sizes.length → Bytes (a r)) (small : Ty.u8.Fits x)
    (pre : i ≤ q.l) (pre' : j ≤ q.m) :
    let xs := q.schedule oracle x i j cursor a
    let b := effect oracle x xs cursor a
    ∃ t, (∀ fuel, max i j < fuel → q.run oracle fuel (Grid.initial q.sizes.length a i x j) cursor =
        some (t,cursor+i*j)) ∧ State q.sizes t b ∧ Provenance xs oracle cursor x a b ∧
      Vacant t q.sizes.length ∧
      ∀ d, q.sizes.length+2 < d → t d = none ∨ ∃ v : Scalar, t d = some (.scalar v) := by
  let r := q.sizes.length
  let s := Grid.initial r a i x j
  have base : State q.sizes s a :=
    ⟨fun _ lt => (slot_frame _ _ (by omega)).trans (if_pos lt),len,bytes⟩
  have clear (d : Nat) (late : r+2 < d) : s d = none :=
    (slot_frame _ _ (by omega)).trans (Forest.initial_free _ _ _ (by omega))
  have free : Vacant s r := fun _ pos => ⟨clear _ (by omega),clear _ (by omega)⟩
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

end Makoto.S1.Grid
