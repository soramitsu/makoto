import GridRunBranch

/-! A single induction for both countdowns. The current loop consumes
one unit of fuel per test. Each call to the body keeps its own budget,
so an inner loop can start afresh on every row. -/
namespace Makoto.S1.Grid
open Forest (Roots Action Delta effect)

variable {ns : List Nat} {s : Frame} {a : Roots} {x : Int}
  {site src dst i k bound cursor gap : Nat} {oracle : Heap.Oracle}
  {body : Nat → Action} {visit : Visit}

private def lowered (s : Frame) (dst k : Nat) : Frame :=
  let t := setSlot s (dst+1) (some (.scalar (.flag true)))
  let u := setSlot t (dst+2) (some (.num .usize k))
  setSlot u dst (some (.num .usize k))

private theorem decrement (site : Nat) (act : Action) (fuel cursor : Nat)
    (idx : s dst = some (.num .usize (k+1 : Nat))) (low : k < 2^64) :
    countdown site dst act (fuel+1) s cursor =
      (do
        let (w,next) ← act (lowered s dst k) cursor
        countdown site dst act fuel w next) := by
  let t := setSlot s (dst+1) (some (.scalar (.flag true)))
  let u := setSlot t (dst+2) (some (.num .usize k))
  have test : t dst = some (.num .usize (k+1 : Nat)) :=
    (slot_frame _ _ (by omega)).trans idx
  have sub := Dynamic.decrement (dst := dst+2) ⟨6,site+3⟩ test low
  have set := Dynamic.update_copy (src := dst+2) (dst := dst) (s := u) (k := k)
    ⟨6,site+4⟩ (if_pos rfl)
  unfold t at sub
  unfold u t at set
  simp only [countdown,Dynamic.cmp_gt ⟨6,site+2⟩ idx,Forest.read_flag,Except.toOption,Bind.bind,
    Option.bind,decide_eq_true (show k+1 > 0 by omega),if_true,sub,set]
  rfl

def BodyOK (ns : List Nat) (oracle : Heap.Oracle) (x : Int) (dst i bound : Nat)
    (body : Nat → Action) (visit : Visit) (s : Frame) (gap : Nat := 13) :=
  ∀ k < i, ∀ t c b, Ready ns t b x gap → Delta ns.length dst (ns.length+gap+28) s t →
    t dst = some (.num .usize k) →
    Complete ns oracle x (dst+3) bound body (visit k c b) t c b gap

private theorem countdown_ok (site cursor : Nat)
    (ready : Ready ns s a x gap) (idx : s dst = some (.num .usize i))
    (low : ns.length+1 < dst) (high : dst+3 ≤ ns.length+gap)
    (small : i < 2^64) (each : BodyOK ns oracle x dst i bound body visit s gap) :
    let xs := tour oracle x visit i cursor a
    ∃ t, (∀ fuel inner, i < fuel → bound < inner →
      countdown site dst (body inner) fuel s cursor = some (t,cursor+xs.length)) ∧
      Ready ns t (effect oracle x xs cursor a) x gap ∧ Delta ns.length dst (ns.length+gap+28) s t := by
  induction i generalizing cursor s a with
  | zero =>
    let t := setSlot s (dst+1) (some (.scalar (.flag false)))
    have d : Delta ns.length dst (dst+3) s t := Delta.slot s _ (by omega) (by omega)
    refine ⟨t,?_,ready.transfer (ready.base.slot _ (by omega)) d low (by intros; omega),
      d.widen (by omega) (by omega)⟩
    rintro (_|f) inner enough _
    · omega
    simp [countdown,Dynamic.cmp_gt ⟨6,site+2⟩ idx,Forest.read_flag,Except.toOption,t,tour]
  | succ k ih =>
    let t := setSlot s (dst+1) (some (.scalar (.flag true)))
    let u := setSlot t (dst+2) (some (.num .usize k))
    let v := lowered s dst k
    have d : Delta ns.length dst (dst+3) s v :=
      (Delta.slot s (.flag true) (by omega) (by omega)).trans
        ((Delta.slot t (.num .usize k) (by omega) (by omega)).trans
          (Delta.slot u (.num .usize k) (by omega) (by omega)))
    have current : Ready ns v a x gap := ready.transfer
      (((ready.base.slot _ (by omega)).slot _ (by omega)).slot _ (by omega))
      d low (by intros; omega)
    have advance := d.widen (p := dst) (q := ns.length+gap+28) (by omega) (by omega)
    obtain ⟨w,run,stored,frame⟩ := each k (by omega) v cursor a current advance (if_pos rfl)
    have next : w dst = some (.num .usize k) :=
      (frame.off _ (by omega) (by omega)).trans (if_pos rfl)
    have step := advance.trans (frame.widen (by omega) (by omega))
    obtain ⟨out,tail,last,final⟩ := ih (cursor+(visit k cursor a).length) stored next (by omega)
      (fun j lt p c b ok d' => each j (by omega) p c b ok (step.trans d'))
    simp only [tour,Forest.effect_append,List.length_append,← Nat.add_assoc]
    refine ⟨out,?_,last,step.trans final⟩
    rintro (_|f) inner enough room
    · omega
    rw [decrement _ _ _ _ idx (by omega)]
    unfold v at run
    rw [run inner room]
    exact tail f inner (by omega) room

theorem start_ok (site cursor : Nat)
    (ready : Ready ns s a x gap) (idx : s src = some (.num .usize i))
    (low : ns.length+1 < dst) (high : dst+3 ≤ ns.length+gap)
    (small : i < 2^64) (each : BodyOK ns oracle x dst i bound body visit s gap) :
    Complete ns oracle x dst (max i bound)
      (fun fuel => start site src dst (body fuel) fuel)
      (tour oracle x visit i cursor a) s cursor a gap := by
  let t := setSlot s dst (some (.num .usize i))
  have d : Delta ns.length dst (dst+1) s t := Delta.slot s _ (by omega) (by omega)
  have current := ready.transfer (ready.base.slot _ (by omega)) d low (by intros; omega)
  have init := d.widen (p := dst) (q := ns.length+gap+28) (by omega) (by omega)
  obtain ⟨out,run,stored,last⟩ := countdown_ok (i := i) (dst := dst) (body := body)
    (visit := visit) (oracle := oracle) (bound := bound) site cursor current (if_pos rfl)
    low high small (fun k lt p c b ok frame => each k lt p c b ok (init.trans frame))
  refine ⟨out,?_,stored,init.trans last⟩
  intro fuel enough
  simp only [start,Dynamic.init_copy ⟨6,site⟩ idx]
  exact run fuel fuel (by omega) (by omega)

end Makoto.S1.Grid
