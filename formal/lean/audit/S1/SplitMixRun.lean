import SplitMixStep

/-! At every fresh visit both endpoint offsets are fetched from
the immutable cast slots. Each inner countdown restarts from the
original second parameter, after the effects of the preceding row. -/
namespace Makoto.S1.SplitMix
open Forest (Roots State Delta Action effect Provenance trace)
open Grid (tour start start_ok Ready Complete)
open SignedSlice (atU)
set_option maxHeartbeats 1800000

def conversions (s : Frame) : Nat → Option Frame
  | 0 => some s
  | i+1 => do
    let t ← conversions s i
    (execute ⟨6,i⟩ t (.bind (12+i) (.cast (.copy (6+i)) .usize false))).toOption

def nested (act : Action) (fuel : Nat) (s : Frame) (c : Nat) : Option (Frame × Nat) := do
  let t ← conversions s 6
  start 6 3 18 (start 11 5 21 (body act) fuel) fuel t c

def run (oracle : Heap.Oracle) := nested (attempt oracle)

def schedule (p : Values) (oracle : Heap.Oracle) (x : Int) (i j c : Nat) (a : Roots) :=
  tour oracle x (fun n => tour oracle x (visit p n) j) i c a

variable {q : Shape} {p : Values} {s : Frame} {a : Roots} {x : Int}
  {i j c : Nat} {oracle : Heap.Oracle}

theorem schedule_length : (schedule p oracle x i j c a).length = i*j := by
  apply Grid.tour_length
  intro n d b
  simpa only [Nat.mul_one] using (Grid.tour_length (oracle := oracle) (x := x)
    (i := j) (cursor := d) (a := b) (visit := visit p n) 1 (fun _ _ _ => rfl))

theorem within (b : q.Bounded) (safe : q.Safe) (input : q.Input p)
    (pre : i ≤ q.u) (pre' : j ≤ q.v) : Forest.Within q.sizes (schedule p oracle x i j c a) := by
  apply Grid.tour_all
  intro n lt d z
  apply Grid.tour_all
  intro m le w y t mem
  obtain rfl := List.mem_singleton.mp mem
  exact values_fit b safe input (Nat.lt_of_lt_of_le lt pre) (Nat.lt_of_lt_of_le le pre')

def Args (s : Frame) (p : Values) := ∀ j < 6, s (6+j) = some (.num .i64 (p.offset j))

theorem converted (safe : q.Safe) (input : q.Input p) (args : Args s p) :
    ∀ n ≤ 6, ∃ t, conversions s n = some t ∧ Delta 0 12 (12+n) s t ∧
      ∀ r < n, t (12+r) = some (.num .usize (p.offset r).toNat) := by
  intro n limit
  induction n with
  | zero => exact ⟨s,rfl,Delta.refl,by simp⟩
  | succ j ih =>
    obtain ⟨v,run,d,slots⟩ := ih (by omega)
    have typed : Projection.Word 64 (p.offset j) := by
      have w := cast_words safe input
      have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;>
        first | exact w.1 | exact w.2.1 | exact w.2.2.1 | exact w.2.2.2.1 |
          exact w.2.2.2.2.1 | exact w.2.2.2.2.2
    have src := (d.off (6+j) (by omega) (by omega)).trans (args j (by omega))
    have cast := SignedSlice.cast_ok j (12+j) src typed.1 (by unfold Projection.Word at typed; omega)
    refine ⟨atU v (12+j) (p.offset j).toNat,by simp [conversions,run,cast,Except.toOption],
      (d.widen (by omega) (by omega)).trans (Delta.slot _ _ (by omega) (by omega)),?_⟩
    intro r lt
    by_cases eq : r = j
    · subst r
      simp [atU,setSlot]
    exact (slot_frame _ _ (by omega)).trans (slots r (by omega))

theorem nested_ok (b : q.Bounded) (safe : q.Safe) (input : q.Input p) (small : Ty.u8.Fits x)
    (ready : Ready q.sizes s a x 22) (args : Args s p)
    (outer : s 3 = some (.num .usize i)) (inner : s 5 = some (.num .usize j))
    (pre : i ≤ q.u) (pre' : j ≤ q.v) :
    Complete q.sizes oracle x 12 (max i j) (run oracle) (schedule p oracle x i j c a) s c a 22 := by
  obtain ⟨v,casts,d,slots⟩ := converted safe input args 6 (by decide)
  have arr : State q.sizes v a :=
    ready.base.agree fun r lt => d.off r (Nat.zero_le _)
      (by simp [Shape.sizes] at lt; omega)
  have d₃ : Delta 3 12 18 s v :=
    ⟨fun r _ h => d.off r (Nat.zero_le _) h,fun r _ => d.scalar r (Nat.zero_le _)⟩
  have now := ready.transfer arr d₃ (by simp [Shape.sizes]) (by simp [Shape.sizes])
  let act := body (attempt oracle)
  let row := fun fuel => start 11 5 21 act fuel
  have each : Grid.BodyOK q.sizes oracle x 18 i j row (fun n => tour oracle x (visit p n) j)
      v 22 := by
    intro n lt t z y state step count
    have seed := (step.off 5 (by simp [Shape.sizes]) (.inl (by decide))).trans
      ((d.off 5 (by decide) (by decide)).trans inner)
    have kept : Offsets p t := Offsets.keep slots step (by decide)
    have inside : Grid.BodyOK q.sizes oracle x 21 j 0 (fun _ => act) (visit p n) t 22 := by
      intro m le w k h current frame value
      exact body_ok b safe input small (Nat.lt_of_lt_of_le lt pre) (Nat.lt_of_lt_of_le le pre')
        current (kept.keep frame (by decide))
        ((frame.off 18 (by simp [Shape.sizes]) (.inl (by decide))).trans count) value
    have innerOK := start_ok 11 z state seed (by simp [Shape.sizes]) (by simp [Shape.sizes])
      (Nat.lt_of_le_of_lt pre' b.2.2.2.2.1) inside
    rw [Nat.max_zero] at innerOK
    exact innerOK
  obtain ⟨u,finished,final,frame⟩ :=
    start_ok 6 c now ((d.off 3 (by decide) (by decide)).trans outer)
      (by simp [Shape.sizes]) (by simp [Shape.sizes]) (Nat.lt_of_le_of_lt pre b.2.2.2.1) each
  refine ⟨u,?_,final,(d₃.widen (by decide) (by simp [Shape.sizes])).trans
    (frame.widen (by decide) (by simp [Shape.sizes]))⟩
  intro fuel room
  simp only [run,nested,casts,Bind.bind,Option.bind]
  exact finished fuel room

def initial (a : Roots) (i : Nat) (x : Int) (j : Nat) (p : Values) : Frame := fun r =>
  if r < 3 then some (.array (a r))
  else if r = 3 then some (.num .usize i)
  else if r = 4 then some (.num .u8 x)
  else if r = 5 then some (.num .usize j)
  else if r < 12 then some (.num .i64 (p.offset (r-6))) else none

def CorrectRun (q : Shape) (execute : Heap.Oracle → Nat → Action) :=
  ∀ (oracle : Heap.Oracle) (c : Nat) (a : Roots) (i j : Nat) (x : Int) (p : Values),
    (∀ r, r < 3 → (a r).length = Forest.size q.sizes r) →
    (∀ r, r < 3 → Forest.Bytes (a r)) → Ty.u8.Fits x → i ≤ q.u → j ≤ q.v → q.Input p →
    let xs := schedule p oracle x i j c a
    let out := effect oracle x xs c a
    ∃ t, (∀ fuel, max i j < fuel → execute oracle fuel (initial a i x j p) c = some (t,c+i*j)) ∧
      State q.sizes t out ∧ Provenance xs oracle c x a out ∧
      t 25 = none ∧ t 26 = none ∧
      ∀ r, 12 ≤ r → t r = none ∨ ∃ v : Scalar, t r = some (.scalar v)

def Shape.Correct (q : Shape) := CorrectRun q run

theorem Shape.correct (b : q.Bounded) (safe : q.Safe) : q.Correct := by
  intro oracle c a i j x p len typed small pre pre' input
  let s := initial a i x j p
  have args : Args s p := by
    intro k lt
    simp [s,initial,show ¬6+k < 3 by omega,show 6+k ≠ 3 by omega,
      show 6+k ≠ 4 by omega,show 6+k ≠ 5 by omega,show 6+k < 12 by omega]
  have free (r : Nat) (far : 12 ≤ r) : s r = none := by
    simp [s,initial,show ¬r < 3 by omega,show r ≠ 3 by omega,
      show r ≠ 4 by omega,show r ≠ 5 by omega,show ¬r < 12 by omega]
  have ready : Ready q.sizes s a x 22 := by
    refine ⟨⟨fun _ lt => if_pos lt,len,typed⟩,rfl,?_⟩
    intro r loc
    simp [Shape.sizes] at loc
    exact ⟨free _ (by omega),free _ (by omega)⟩
  obtain ⟨t,run,final,frame⟩ := nested_ok (oracle := oracle) (c := c) b safe input small
    ready args rfl rfl pre pre'
  rw [schedule_length] at run
  have empty := final.free 25 (.inl rfl)
  let xs := schedule p oracle x i j c a
  have reads (r d : Nat) : (effect oracle x xs c a r)[d]? =
      (trace oracle xs c (.cell r d)).get a x :=
    Forest.trace_get (within b safe input pre pre') len (.cell r d)
  refine ⟨t,run,final.base,⟨reads,?_,?_⟩,empty.1,empty.2,?_⟩
  · intro r d off
    rw [reads,Forest.trace_off off]
    rfl
  · intro r d draw src
    obtain ⟨lo,hi,yes⟩ := Forest.trace_box src
    exact ⟨lo,hi,yes,(reads r d).trans (by rw [src]; rfl)⟩
  intro r far
  rcases frame.scalar r (show 3 ≤ r by omega) with same | scalar
  · exact .inl (same.trans (free r far))
  exact .inr scalar

end Makoto.S1.SplitMix
