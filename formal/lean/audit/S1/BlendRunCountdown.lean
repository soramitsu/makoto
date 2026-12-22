import BlendRunSchedule
import GridRunCountdown

/-! The body restarts with the full fuel bound and with the same
five signed arithmetic and cast slots at every iteration. A completed
visit restores its owning slots and cannot change the current counter. -/
namespace Makoto.S1.Blend
open Forest (Action Attempts Roots State Delta effect)
open Grid (countdown start lowered decrement Visit tour)

variable {ns : List Nat} {a : Roots} {s : Frame} {x : Int} {oracle : Heap.Oracle}
  {i bound dst src : Nat} {code : Code} {act : Nat → Action} {visit : Visit}

def Complete (ns : List Nat) (oracle : Heap.Oracle) (x : Int) (code : Code)
    (lo dst bound : Nat) (act : Nat → Action) (xs : Attempts) (s : Frame) (cursor : Nat)
    (a : Roots) :=
  ∃ t, (∀ fuel, bound < fuel → act fuel s cursor = some (t,cursor+xs.length)) ∧
    State ns t (effect oracle x xs cursor a) ∧ Code.Free t dst code ∧
    Delta ns.length lo (dst+code.slots) s t

def BodyOK (ns : List Nat) (oracle : Heap.Oracle) (x : Int) (code : Code)
    (dst i bound : Nat) (act : Nat → Action) (visit : Visit) (s : Frame) (inv : Roots → Prop) :=
  ∀ k < i, ∀ t c b, inv b → State ns t b → Code.Free t (dst+8) code →
    Delta ns.length dst (dst+8+code.slots) s t → t dst = some (.num .usize k) →
    Complete ns oracle x code (dst+3) (dst+8) bound act (visit k c b) t c b

theorem countdown_ok (site cursor : Nat)
    (base : State ns s a) (free : Code.Free s (dst+8) code) (idx : s dst = some (.num .usize i))
    (low : ns.length ≤ dst) (small : i < 2^64)
    (inv : Roots → Prop) (initial : inv a)
    (keep : ∀ u < i, ∀ c b, inv b → inv (effect oracle x (visit u c b) c b))
    (each : BodyOK ns oracle x code dst i bound act visit s inv) :
    let xs := tour oracle x visit i cursor a
    ∃ t, (∀ fuel inner, i < fuel → bound < inner →
      countdown site dst (act inner) fuel s cursor = some (t,cursor+xs.length)) ∧
      State ns t (effect oracle x xs cursor a) ∧ Code.Free t (dst+8) code ∧
      Delta ns.length dst (dst+8+code.slots) s t := by
  induction i generalizing cursor s a with
  | zero =>
    let t := setSlot s (dst+1) (some (.scalar (.flag false)))
    have d : Delta ns.length dst (dst+3) s t := Delta.slot s _ (by omega) (by omega)
    refine ⟨t,?_,base.slot _ (by omega),free.keep (fun j _ _ => d.off j (by omega) (by omega)),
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
    have current : State ns v a := ((base.slot _ (by omega)).slot _ (by omega)).slot _ (by omega)
    have reserved := free.keep (t := v) fun j _ _ => d.off j (by omega) (by omega)
    have advance := d.widen (p := dst) (q := dst+8+code.slots) (by omega) (by omega)
    obtain ⟨w,run,stored,vacant,frame⟩ :=
      each k (by omega) v cursor a initial current reserved advance (if_pos rfl)
    have next : w dst = some (.num .usize k) :=
      (frame.off _ (by omega) (by omega)).trans (if_pos rfl)
    have step := advance.trans (frame.widen (by omega) (by omega))
    obtain ⟨out,tail,last,clear,final⟩ :=
      ih (cursor+(visit k cursor a).length) stored vacant next (by omega)
      (keep k (by omega) cursor a initial) (fun j lt => keep j (by omega))
      (fun j lt p c b kept ok free' d' => each j (by omega) p c b kept ok free' (step.trans d'))
    simp only [tour,Forest.effect_append,List.length_append,← Nat.add_assoc]
    refine ⟨out,?_,last,clear,step.trans final⟩
    rintro (_|f) inner enough room
    · omega
    rw [decrement _ _ _ _ idx (by omega)]
    unfold v at run
    rw [run inner room]
    exact tail f inner (by omega) room

theorem start_ok (site cursor : Nat)
    (base : State ns s a) (free : Code.Free s (dst+8) code) (idx : s src = some (.num .usize i))
    (low : ns.length ≤ dst) (small : i < 2^64)
    (inv : Roots → Prop) (initial : inv a)
    (keep : ∀ u < i, ∀ c b, inv b → inv (effect oracle x (visit u c b) c b))
    (each : BodyOK ns oracle x code dst i bound act visit s inv) :
    Complete ns oracle x code dst (dst+8) (max i bound)
      (fun fuel => start site src dst (act fuel) fuel)
      (tour oracle x visit i cursor a) s cursor a := by
  let t := setSlot s dst (some (.num .usize i))
  have d : Delta ns.length dst (dst+1) s t := Delta.slot s _ (by omega) (by omega)
  have current := free.keep (t := t) fun j _ _ => d.off j (by omega) (by omega)
  have init := d.widen (p := dst) (q := dst+8+code.slots) (by omega) (by omega)
  obtain ⟨out,run,stored,clear,last⟩ := countdown_ok (i := i) (dst := dst) (act := act)
    (visit := visit) (oracle := oracle) (bound := bound) site cursor (base.slot _ low)
    current (if_pos rfl) low small inv initial keep
    (fun k lt p c b kept ok free' frame => each k lt p c b kept ok free' (init.trans frame))
  refine ⟨out,?_,stored,clear,init.trans last⟩
  intro fuel enough
  simp only [start,Dynamic.init_copy ⟨6,site⟩ idx]
  exact run fuel fuel (by omega) (by omega)

end Makoto.S1.Blend
