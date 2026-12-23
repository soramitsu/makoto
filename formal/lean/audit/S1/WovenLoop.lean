import WovenStep

/-! Countdown induction with independent budgets for the two loops.
The next visit starts at the preceding visit's actual oracle cursor. -/
namespace Makoto.S1.Woven
open Forest (Action Roots Delta)
open Grid (lowered countdown decrement start)

abbrev Visit := Nat → Nat → Roots → List Nat

def tour (q : Shape) (oracle : Heap.Oracle) (x : Int) (visit : Visit) : Visit
  | 0,_,_ => []
  | k+1,c,a =>
    let xs := visit k c a
    xs ++ tour q oracle x visit k (c+xs.length) (effect q oracle x xs c a)

def Complete (q : Shape) (oracle : Heap.Oracle) (x : Int) (dst : Nat)
    (act : Action) (xs : List Nat) (s : Frame) (c : Nat) (a : Roots) :=
  ∃ t, act s c = some (t,c+xs.length) ∧ Ready q t (effect q oracle x xs c a) x ∧
    Delta q.n dst q.stopSlot s t

def Each (q : Shape) (oracle : Heap.Oracle) (x : Int) (dst i : Nat)
    (act : Action) (visit : Visit) (s : Frame) :=
  ∀ k < i, ∀ t c b, Ready q t b x → Delta q.n dst q.stopSlot s t →
    t dst = some (.num .usize k) → Complete q oracle x (dst+3) act (visit k c b) t c b

variable {q : Shape} {oracle : Heap.Oracle} {x : Int} {visit : Visit}
  {a : Roots} {s : Frame} {act : Action} {src dst i fuel cursor : Nat}

theorem effect_append {xs ys : List Nat} :
    effect q oracle x (xs ++ ys) cursor a =
      effect q oracle x ys (cursor+xs.length) (effect q oracle x xs cursor a) := by
  induction xs generalizing cursor a with
  | nil => simp [effect]
  | cons k ks ih =>
    simp only [List.cons_append,List.length_cons,effect,ih]
    rw [show cursor+1+ks.length = cursor+(ks.length+1) by omega]

theorem countdown_ok (site : Nat) (ready : Ready q s a x) (idx : s dst = some (.num .usize i))
    (low : q.n+1 < dst) (high : dst+3 ≤ q.first)
    (small : i < 2^64) (enough : i < fuel) (each : Each q oracle x dst i act visit s) :
    Complete q oracle x dst (countdown site dst act fuel)
      (tour q oracle x visit i cursor a) s cursor a := by
  have := q.order
  induction i generalizing cursor s a fuel with
  | zero =>
    let t := setSlot s (dst+1) (some (.scalar (.flag false)))
    have d : Delta q.n dst (dst+3) s t := Delta.slot s _ (by omega) (by omega)
    refine ⟨t,?_,ready.transfer (ready.base.slot _ (by unfold Shape.n at low; omega)) d
      low (by omega) (by omega),d.widen (by omega) (by omega)⟩
    cases fuel with
    | zero => omega
    | succ f => simp [countdown,Dynamic.cmp_gt ⟨6,site+2⟩ idx,Forest.read_flag,Except.toOption,t,tour]
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      let t := setSlot s (dst+1) (some (.scalar (.flag true)))
      let u := setSlot t (dst+2) (some (.num .usize k))
      let v := lowered s dst k
      have d : Delta q.n dst (dst+3) s v :=
        (Delta.slot s (.flag true) (by omega) (by omega)).trans
          ((Delta.slot t (.num .usize k) (by omega) (by omega)).trans
            (Delta.slot u (.num .usize k) (by omega) (by omega)))
      have lo : q.sizes.length ≤ dst := Nat.le_trans (Nat.le_succ _) (Nat.le_of_lt low)
      have current : Ready q v a x := ready.transfer
        (((ready.base.slot _ (by omega)).slot _ (by omega)).slot _ lo)
        d low (by omega) (by omega)
      have advance := d.widen (p := dst) (q := q.stopSlot) (by omega) (by omega)
      obtain ⟨w,run,stored,frame⟩ := each k (by omega) v cursor a current advance (if_pos rfl)
      have next : w dst = some (.num .usize k) :=
        (frame.off _ (by omega) (by omega)).trans (if_pos rfl)
      have step := advance.trans (frame.widen (by omega) (by omega))
      obtain ⟨out,tail,last,final⟩ :=
        ih (cursor := cursor+(visit k cursor a).length) (fuel := f) stored next (by omega) (by omega)
          (fun j lt p c b ok d' => each j (by omega) p c b ok (step.trans d'))
      simp only [tour,effect_append,List.length_append,← Nat.add_assoc,Complete]
      refine ⟨out,?_,last,step.trans final⟩
      rw [decrement _ _ _ _ idx (by omega)]
      unfold v at run
      rw [run]
      exact tail

theorem start_ok (site : Nat) (ready : Ready q s a x) (idx : s src = some (.num .usize i))
    (low : q.n+1 < dst) (high : dst+3 ≤ q.first)
    (small : i < 2^64) (enough : i < fuel) (each : Each q oracle x dst i act visit s) :
    Complete q oracle x dst (start site src dst act fuel)
      (tour q oracle x visit i cursor a) s cursor a := by
  have := q.order
  let t := setSlot s dst (some (.num .usize i))
  have d : Delta q.n dst (dst+1) s t := Delta.slot s _ (by omega) (by omega)
  have current := ready.transfer (ready.base.slot _ (by unfold Shape.n at low; omega)) d low
    (by omega) (by omega)
  have init := d.widen (p := dst) (q := q.stopSlot) (by omega) (by omega)
  obtain ⟨out,run,stored,last⟩ := countdown_ok (cursor := cursor) (dst := dst) (act := act)
    (visit := visit) (oracle := oracle) site current (if_pos rfl) low high small enough
    (fun k lt p c b ok frame => each k lt p c b ok (init.trans frame))
  refine ⟨out,?_,stored,init.trans last⟩
  simp only [start,Dynamic.init_copy ⟨6,site⟩ idx]
  exact run

end Makoto.S1.Woven
