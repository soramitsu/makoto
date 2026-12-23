import MultiFrameCells
import SplitMixRanges
import DispatchRun

/-! Every attempt executes both checked additions before requesting a
box. A refusal skips the helper and preserves the two mutable roots. -/
namespace Makoto.S1.MultiFrame
open Forest (Roots State Action Delta)
open Grid (start start_ok Ready Complete tour)
open SignedSlice (atU)
set_option maxHeartbeats 1300000

def body (act : Action) : Action := fun s c => do
  let t ← (execute ⟨6,10⟩ s (.bind 12 (.binary .add (.copy 3) (.copy 6)))).toOption
  let u ← (execute ⟨6,11⟩ t (.bind 13 (.binary .add (.copy 12) (.copy 9)))).toOption
  act u c

def nested (act : Action) (fuel : Nat) := start 0 5 6 (start 5 5 9 (body act) fuel) fuel

def run (q : Shape) (oracle : Heap.Oracle) := nested (q.call.step oracle 3 13 14 12)
def visit (q : Shape) (i n : Nat) : Grid.Visit := fun m _ _ => [(i+n+m,q.call)]
def schedule (q : Shape) (oracle : Heap.Oracle) (x : Int) (i j c : Nat) (a : Roots) :=
  tour oracle x (fun n => tour oracle x (visit q i n) j) j c a

variable {q : Shape} {s : Frame} {a : Roots} {x : Int}
  {i j n m c : Nat} {oracle : Heap.Oracle}

theorem schedule_length : (schedule q oracle x i j c a).length = j*j := by
  apply Grid.tour_length
  intro n d b
  simpa only [Nat.mul_one] using (Grid.tour_length (oracle := oracle) (x := x)
    (i := j) (cursor := d) (a := b) (visit := visit q i n) 1 (fun _ _ _ => rfl))

theorem reached (safe : q.Safe) (steps : j ≤ q.m) (lt : n < j) (le : m < j) :
    q.Live ∧ n+m ≤ q.span := by
  have first := safe.2.1
  have second := safe.2.2.1 (by omega)
  unfold Shape.Live Shape.span
  omega

theorem step_ok (b : q.Bounded) (safe : q.Safe) (small : Ty.u8.Fits x)
    (lim : i ≤ q.l) (live : q.Live) (le : n+m ≤ q.span) (ready : Ready q.sizes s a x 11)
    (root : s 3 = some (.num .usize i)) (outer : s 6 = some (.num .usize n))
    (inner : s 9 = some (.num .usize m)) :
    Complete q.sizes oracle x 12 0 (fun _ => body (q.call.step oracle 3 13 14 12))
      (visit q i n m c a) s c a 11 := by
  have bound := max_bound b safe live
  have fit := Dispatch.fits_mono (safe.2.2.2.1 live).1 (show i+n+m ≤ q.l + q.span by omega)
  have first := SplitMix.add_ok 10 12 root outer (by omega)
  let t := atU s 12 (i+n)
  have kept : t 9 = some (.num .usize m) := (slot_frame _ _ (by decide)).trans inner
  have second := SplitMix.add_ok 11 13 (show t 12 = some (.num .usize (↑(i+n : Nat))) from rfl)
    kept (by omega)
  let u := atU t 13 (i+n+m)
  have store : State q.sizes u a := (ready.base.slot _ (show 3 ≤ 12 by decide)).slot _
    (show 3 ≤ 13 by decide)
  have d : Delta 3 12 14 s u := (Delta.slot s _ (by decide) (by decide)).trans
    (Delta.slot t _ (by decide) (by decide))
  have now := ready.transfer store d (by simp [Shape.sizes]) (by simp [Shape.sizes])
  obtain ⟨v,call,arr,frame⟩ := Forest.Call.step_ok 12 oracle c store
    (show u 13 = some (.num .usize (↑(i+n+m : Nat))) from rfl)
    now.arg small (dst := 14) (by decide) (by simp [Shape.sizes]) b.1 b.2.2.2.2.2.1 fit
    (now.free 14 (.inl rfl))
  refine ⟨v,?_,?_,(d.widen (by decide) (by simp [Shape.sizes])).trans
    (frame.widen (by decide) (by simp [Shape.sizes]))⟩
  · intro fuel enough
    unfold u t at call
    unfold t at second
    simp only [body,first,second,Except.toOption,Bind.bind,Option.bind]
    exact call
  simp only [visit,Forest.effect]
  exact now.transfer arr frame (by simp [Shape.sizes]) (by simp [Shape.sizes])

theorem nested_ok (b : q.Bounded) (safe : q.Safe) (small : Ty.u8.Fits x)
    (ready : Ready q.sizes s a x 11)
    (root : s 3 = some (.num .usize i)) (seed : s 5 = some (.num .usize j))
    (lim : i ≤ q.l) (steps : j ≤ q.m) :
    Complete q.sizes oracle x 6 j (run q oracle) (schedule q oracle x i j c a) s c a 11 := by
  let act := body (q.call.step oracle 3 13 14 12)
  let row := fun fuel => start 5 5 9 act fuel
  have word := Nat.lt_of_le_of_lt steps b.2.2.1
  have each : Grid.BodyOK q.sizes oracle x 6 j j row
      (fun n => tour oracle x (visit q i n) j) s 11 := by
    intro n lt t d y ready' delta count
    have same := (delta.off 5 (by simp [Shape.sizes]) (.inl (by decide))).trans seed
    have base := (delta.off 3 (by simp [Shape.sizes]) (.inl (by decide))).trans root
    have inner : Grid.BodyOK q.sizes oracle x 9 j 0 (fun _ => act) (visit q i n) t 11 := by
      intro m le u e z now frame value
      obtain ⟨live,hi⟩ := reached safe steps lt le
      exact step_ok b safe small lim live hi now
        ((frame.off 3 (by simp [Shape.sizes]) (.inl (by decide))).trans base)
        ((frame.off 6 (by simp [Shape.sizes]) (.inl (by decide))).trans count) value
    have innerOK := start_ok 5 d ready' same (by simp [Shape.sizes]) (by simp [Shape.sizes])
      word inner
    rw [Nat.max_zero] at innerOK
    exact innerOK
  have result := start_ok 0 c ready seed (by simp [Shape.sizes]) (by simp [Shape.sizes]) word each
  rw [Nat.max_self] at result
  exact result

end Makoto.S1.MultiFrame
