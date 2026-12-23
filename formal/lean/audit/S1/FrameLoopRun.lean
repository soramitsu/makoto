import FrameLoopSyntax
import DispatchRun

/-! Thread the actual allocation cursor through all attempts. The
stable index and the box payload survive the scratch writes. A grant
uses the mixed helper and a refusal leaves the roots as they were. -/
namespace Makoto.S1.FrameLoop
open Forest (Roots State Provenance effect trace Within Action)

def Shape.code (q : Shape) := Dispatch.Code.call q.call .done
def Shape.visit (q : Shape) (i : Nat) : Grid.Visit := fun _ _ _ => [(i,q.call)]
def Shape.schedule (q : Shape) (i j : Nat) := List.replicate j (i,q.call)

def run (q : Shape) (oracle : Heap.Oracle) :=
  Grid.start 0 5 6 (q.call.step oracle 3 3 9 5)

variable {q : Shape} {i j d : Nat} {oracle : Heap.Oracle} {a : Roots} {x : Int} {s : Frame}

theorem schedule_eq :
    Grid.tour oracle x (q.visit i) j d a = q.schedule i j := by
  induction j generalizing d a with
  | zero => rfl
  | succ j ih =>
    rw [Grid.tour,ih]
    simp [Shape.visit,Shape.schedule,List.replicate_succ]

theorem within (bound : q.Bounded) (safe : q.Safe) (lim : i ≤ q.l) (steps : j ≤ q.m) :
    Within q.sizes (q.schedule i j) := by
  intro u mem
  obtain ⟨pos,rfl⟩ := List.mem_replicate.mp mem
  have := safe.2.1
  exact ⟨bound.2.2.2.2.1,Dispatch.fits_mono (safe.2.2.1 (by omega)).1 lim⟩

theorem untouched (safe : q.Safe) (steps : j ≤ q.m) :
    ¬ Forest.written oracle q.root (i+q.offset) (q.schedule i j) d := by
  induction j generalizing d with
  | zero => exact id
  | succ j ih =>
    rw [Shape.schedule,List.replicate_succ,Forest.written]
    rintro (⟨_,hit⟩|tail)
    · have := safe.2.1
      obtain ⟨fit,off⟩ := safe.2.2.1 (by omega)
      have left : q.a < q.b := fit.1.1
      have right : q.e < q.f := fit.2.2.1
      cases flag : q.box <;>
        simp [Shape.root,Shape.call,Shape.Off,Shape.range,flag] at hit off <;> omega
    exact ih (d := d+1) (by omega) tail

theorem provenance (bound : q.Bounded) (safe : q.Safe)
    (len : ∀ r, r < 3 → (a r).length = Forest.size q.sizes r)
    (lim : i ≤ q.l) (steps : j ≤ q.m) :
    Provenance (q.schedule i j) oracle d x a (effect oracle x (q.schedule i j) d a) := by
  have reads (r u : Nat) : (effect oracle x (q.schedule i j) d a r)[u]? =
      (trace oracle (q.schedule i j) d (.cell r u)).get a x :=
    Forest.trace_get (within bound safe lim steps) len (.cell r u)
  refine ⟨reads,?_,?_⟩
  · intro r u off
    rw [reads,Forest.trace_off off]
    rfl
  intro r u draw src
  obtain ⟨lo,hi,yes⟩ := Forest.trace_box src
  exact ⟨lo,hi,yes,(reads r u).trans (by rw [src]; rfl)⟩

theorem stable_prefix (bound : q.Bounded) (safe : q.Safe)
    (len : ∀ r, r < 3 → (a r).length = Forest.size q.sizes r)
    (lim : i ≤ q.l) (steps : j ≤ q.m) :
    ∀ k ≤ j, (effect oracle x (q.schedule i k) d a q.root)[i+q.offset]? =
      (a q.root)[i+q.offset]? := by
  intro k before
  have low := Nat.le_trans before steps
  exact (provenance bound safe len lim low).frame _ _ (untouched safe low)

theorem complete (bound : q.Bounded) (safe : q.Safe) (base : State q.sizes s a)
    (ps : Dispatch.Params 3 s i x j) (small : Ty.u8.Fits x)
    (free : Dispatch.Code.Free s 9 q.code) (lim : i ≤ q.l) (steps : j ≤ q.m) :
    Dispatch.Complete q.sizes oracle x q.code 6 9 (max j 0) (run q oracle)
      (q.schedule i j) s d a := by
  rw [← schedule_eq (oracle := oracle) (d := d) (a := a) (x := x)]
  apply Dispatch.start_ok (act := fun _ => q.call.step oracle 3 3 9 5) (src := 5)
    0 d base free ps.second (by change 3 ≤ 6; decide) (Nat.lt_of_le_of_lt steps bound.2.2.1)
  intro k lt t c b current vacant frame _
  have live := safe.2.1
  have input := ps.keep frame (by decide)
  have fit := Dispatch.fits_mono (safe.2.2.1 (by omega)).1 lim
  obtain ⟨u,act,arr,delta⟩ := Forest.Call.step_ok 5 oracle c current input.first input.arg small
    (dst := 9) (by decide) (by change 3 ≤ 3; decide) bound.1 bound.2.2.2.2.1 fit vacant.1
  refine ⟨u,fun _ _ => act,arr,?_,delta.widen (by decide) (Nat.le_refl _)⟩
  exact ⟨⟨(delta.off 9 (by change 3 ≤ 9; decide) (Or.inl (by decide))).trans vacant.1.1,
    (delta.off 10 (by change 3 ≤ 10; decide) (Or.inl (by decide))).trans vacant.1.2⟩,trivial⟩

def CorrectRun (q : Shape) (proc : Heap.Oracle → Nat → Action) :=
  ∀ (oracle : Heap.Oracle) (d i j : Nat) (a : Roots) (x : Int),
    (∀ r, r < 3 → (a r).length = Forest.size q.sizes r) →
    (∀ r, r < 3 → Forest.Bytes (a r)) → Ty.u8.Fits x → i ≤ q.l → j ≤ q.m →
    let xs := q.schedule i j
    let out := effect oracle x xs d a
    ∃ t, (∀ fuel, j < fuel → proc oracle fuel (Dispatch.initial 3 a i x j) d = some (t,d+j)) ∧
      State q.sizes t out ∧ t 9 = none ∧ t 10 = none ∧ Provenance xs oracle d x a out ∧
      (∀ k ≤ j, (effect oracle x (q.schedule i k) d a q.root)[i+q.offset]? =
        (a q.root)[i+q.offset]?) ∧
      (Dispatch.takeYes q.root q.offset q.pre i a = true →
        Dispatch.takeYes q.root q.offset q.post i out = true)

def Shape.Correct (q : Shape) := CorrectRun q (run q)

theorem Shape.correct (bound : q.Bounded) (safe : q.Safe) : q.Correct := by
  intro oracle d i j a x len bytes small lim steps
  let s := Dispatch.initial 3 a i x j
  have base : State q.sizes (Forest.initial 3 a i x) a := ⟨fun _ lt => if_pos lt,len,bytes⟩
  have state : State q.sizes s a := base.slot _ (by change 3 ≤ 5; decide)
  have ps : Dispatch.Params 3 s i x j := ⟨rfl,rfl,rfl⟩
  have free : Dispatch.Code.Free s 9 q.code := ⟨⟨rfl,rfl⟩,trivial⟩
  have stable := stable_prefix (oracle := oracle) (d := d) (x := x) bound safe len lim steps
  obtain ⟨t,done,final,vacant,_⟩ := complete (oracle := oracle) (d := d)
    bound safe state ps small free lim steps
  refine ⟨t,?_,final,vacant.1.1,vacant.1.2,provenance bound safe len lim steps,stable,?_⟩
  · intro fuel gt
    simpa only [schedule,List.length_replicate] using done fuel (by omega)
  unfold Dispatch.takeYes
  rw [stable j (Nat.le_refl j)]
  split
  · intro h
    exact decide_eq_true (Int.lt_of_lt_of_le (of_decide_eq_true h) (Int.ofNat_le.mpr safe.2.2.2))
  exact fun h => False.elim (Bool.false_ne_true h)

end Makoto.S1.FrameLoop
