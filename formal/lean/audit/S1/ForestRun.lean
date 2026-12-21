import ForestRunCountdown
import ForestRunOrigin

/-! Exact results on every root at every index, including untouched
cells. These statements hold from arbitrary compatible caller frames
and from a fresh invocation with no pending ownership slots. -/
namespace Makoto.S1.Forest

def Shape.start (q : Shape) :=
  q.sizes.length + match q.form with
    | .straight .. => 2
    | .loop .. => 5
    | .recur .. => 4

variable {q : Shape} {s : Frame} {a : Roots} {i cursor : Nat} {x : Int} {oracle : Heap.Oracle}

theorem Shape.complete (bounded : q.Bounded) (safe : q.Safe) (base : State q.sizes s a)
    (idx : s q.sizes.length = some (.num .usize i))
    (arg : s (q.sizes.length+1) = some (.num .u8 x)) (small : Ty.u8.Fits x)
    (free : Vacant s q.start q.code) (pre : i ≤ q.form.limit) :
    Complete q.sizes s q.code q.start i (fun fuel => q.run oracle fuel s cursor)
      (effect oracle x (q.schedule i) cursor a) (cursor+(q.schedule i).length) := by
  have ord := bounded.2.2.2.2
  have low := Nat.lt_of_le_of_lt pre bounded.2.1
  obtain ⟨ok,fit⟩ := safe
  unfold run schedule start
  unfold start at free
  cases f : q.form <;> rw [f] at free pre fit ok <;> dsimp only at free <;>
    simp only [Form.limit,Form.count,Form.Ok] at pre fit ok
  case straight l =>
    obtain ⟨t,done,arr,clear,frame⟩ := q.code.run_ok 0 oracle cursor base idx arg small (by omega)
      (by omega) (by omega) bounded.1 ord (fit i (by omega)) free
    exact ⟨t,fun _ _ => done,arr,clear,frame⟩
  case loop l v =>
    let n := q.sizes.length
    let t := setSlot s (n+2) (some (.num .usize i))
    have init : State q.sizes t a := base.slot _ (by omega)
    have first : Delta n (n+2) (n+5+q.code.slots) s t :=
      Delta.slot s _ (by omega) (by omega)
    obtain ⟨out,done,arr,clear,frame⟩ := Code.loop_ok (oracle := oracle) (i := i)
      cursor init (if_pos rfl) ((first.off _ (by omega) (by omega)).trans arg) small
      bounded.1 ord (fun k lt => fit k (by omega)) low (free.slot _ (by omega))
    refine ⟨out,?_,arr,clear,first.trans frame⟩
    intro fuel enough
    simp only [Dynamic.init_copy ⟨6,0⟩ idx]
    exact done fuel enough
  case recur l =>
    exact Code.recur_ok cursor base idx arg small bounded.1 ord
      (fun k lt => fit k (by omega)) low free

structure Provenance (xs : Attempts) (oracle : Heap.Oracle) (cursor : Nat)
    (x : Int) (a b : Roots) : Prop where
  reads : ∀ r j, (b r)[j]? = (trace oracle xs cursor (.cell r j)).get a x
  frame : ∀ r j, ¬ written oracle r j xs cursor → (b r)[j]? = (a r)[j]?
  boxed : ∀ r j d, trace oracle xs cursor (.cell r j) = .box d →
    cursor ≤ d ∧ d < cursor+xs.length ∧ oracle d = true ∧ (b r)[j]? = some (.num .u8 x)

def Shape.Correct (q : Shape) :=
  ∀ (oracle : Heap.Oracle) (cursor : Nat) (s : Frame) (a : Roots) (i : Nat) (x : Int),
    State q.sizes s a → s q.sizes.length = some (.num .usize i) →
    s (q.sizes.length+1) = some (.num .u8 x) → Ty.u8.Fits x →
    Vacant s q.start q.code → i ≤ q.form.limit →
    let xs := q.schedule i
    let b := effect oracle x xs cursor a
    Complete q.sizes s q.code q.start i (fun fuel => q.run oracle fuel s cursor) b (cursor+xs.length) ∧
      Provenance xs oracle cursor x a b

theorem Shape.correct (bounded : q.Bounded) (safe : q.Safe) : q.Correct := by
  intro oracle cursor s a i x base idx arg small free pre
  have reads (r j : Nat) : (effect oracle x (q.schedule i) cursor a r)[j]? =
      (trace oracle (q.schedule i) cursor (.cell r j)).get a x :=
    trace_get (Shape.within bounded safe pre) base.len (.cell r j)
  refine ⟨Shape.complete bounded safe base idx arg small free pre,reads,?_,?_⟩
  · intro r j off
    rw [reads,trace_off off]
    rfl
  · intro r j d src
    obtain ⟨lo,hi,yes⟩ := trace_box src
    exact ⟨lo,hi,yes,(reads r j).trans (by rw [src]; rfl)⟩

theorem Shape.Correct.initial (ok : q.Correct)
    (len : ∀ r, r < q.sizes.length → (a r).length = size q.sizes r)
    (bytes : ∀ r, r < q.sizes.length → Bytes (a r)) (small : Ty.u8.Fits x)
    (pre : i ≤ q.form.limit) :
    let xs := q.schedule i
    let b := effect oracle x xs cursor a
    ∃ t, (∀ fuel, i < fuel → q.run oracle fuel (Forest.initial q.sizes.length a i x) cursor =
        some (t,cursor+xs.length)) ∧ State q.sizes t b ∧ Provenance xs oracle cursor x a b ∧
      Vacant t q.start q.code ∧
      ∀ j, q.sizes.length+1 < j → t j = none ∨ ∃ v : Scalar, t j = some (.scalar v) := by
  have base : State q.sizes (Forest.initial q.sizes.length a i x) a :=
    ⟨fun _ lt => if_pos lt,len,bytes⟩
  have late : q.sizes.length+1 < q.start := by unfold start; cases q.form <;> simp
  have free : Vacant (Forest.initial q.sizes.length a i x) q.start q.code :=
    Vacant.of_empty fun _ _ => initial_free _ _ _ (by omega)
  obtain ⟨⟨t,run,arr,clear,frame⟩,source⟩ :=
    ok oracle cursor _ _ _ _ base (initial_count _ _ _ _) (initial_arg _ _ _ _) small free pre
  refine ⟨t,run,arr,source,clear,?_⟩
  intro j pos
  rcases frame.scalar j (by omega) with same | scalar
  · exact .inl (same.trans (initial_free _ _ _ pos))
  exact .inr scalar

end Makoto.S1.Forest
