import ForestRunBlock
import ForestRunRec

/-! Every positive round decrements before selecting the nested path.
The two control forms have the same dynamic schedule. They differ in
the use of frame space and in how updated roots reach the next round. -/
namespace Makoto.S1.Forest

def Complete (ns : List Nat) (s : Frame) (c : Code) (dst i : Nat)
    (run : Nat → Option (Frame × Nat)) (a : Roots) (last : Nat) :=
  ∃ t, (∀ fuel, i < fuel → run fuel = some (t,last)) ∧ State ns t a ∧ Vacant t dst c ∧
    Delta ns.length (ns.length+2) (dst+c.slots) s t

variable {ns : List Nat} {s : Frame} {a : Roots} {c : Code} {x : Int}
  {n k i : Nat} {oracle : Heap.Oracle}

private def compared (n : Nat) (s : Frame) := setSlot s n (some (.scalar (.flag true)))
private def counted (n k : Nat) (s : Frame) := setSlot s n (some (.num .usize k))

private theorem loop_step (body : Action) (fuel cursor : Nat)
    (idx : s (n+2) = some (.num .usize (k+1 : Nat))) (low : k < 2^64) :
    loopBody body n (fuel+1) s cursor =
      (do
        let t := counted (n+2) k (counted (n+4) k (compared (n+3) s))
        let (w,next) ← body t cursor
        loopBody body n fuel w next) := by
  let t := compared (n+3) s
  let u := counted (n+4) k t
  have test : t (n+2) = some (.num .usize (k+1 : Nat)) :=
    (slot_frame _ _ (by omega)).trans idx
  have sub := Dynamic.decrement (dst := n+4) ⟨6,3⟩ test low
  have set := Dynamic.update_copy (src := n+4) (dst := n+2) (s := u) (k := k) ⟨6,4⟩ (if_pos rfl)
  unfold t compared at sub
  unfold u t counted compared at set
  simp only [loopBody,Dynamic.cmp_gt ⟨6,2⟩ idx,read_flag,Except.toOption,Bind.bind,
    Option.bind,decide_eq_true (show k+1 > 0 by omega),if_true,sub,set]
  rfl

private theorem rec_step (body : Action) (plan : Mixed.Plan) (fuel cursor : Nat)
    (idx : s n = some (.num .usize (k+1 : Nat))) (low : k < 2^64) :
    recurse body plan n (fuel+1) s cursor =
      (do
        let (v,next) ← body (counted (n+3) k (compared (n+2) s)) cursor
        let (saved,input) ← Mixed.prepare v plan
        let (out,last) ← recurse body plan n fuel input next
        return (← Mixed.finish plan saved out .unit,last)) := by
  let t := compared (n+2) s
  have test : t n = some (.num .usize (k+1 : Nat)) :=
    (slot_frame _ _ (by omega)).trans idx
  have sub := Dynamic.decrement (dst := n+3) ⟨6,2⟩ test low
  unfold t compared at sub
  simp only [recurse,Dynamic.cmp_gt ⟨6,0⟩ idx,read_flag,Except.toOption,Bind.bind,
    Option.bind,decide_eq_true (show k+1 > 0 by omega),if_true,sub]
  rfl

theorem Code.loop_ok (cursor : Nat) (base : State ns s a)
    (idx : s (ns.length+2) = some (.num .usize i))
    (arg : s (ns.length+1) = some (.num .u8 x)) (small : Ty.u8.Fits x)
    (tiny : ∀ n ∈ ns, n ≤ 65535) (ord : c.Bounded ns.length)
    (fit : ∀ k < i, c.Fits ns k) (low : i < 2^64) (free : Vacant s (ns.length+5) c) :
    Complete ns s c (ns.length+5) i
      (fun fuel => loopBody (c.run oracle ns.length (ns.length+2) (ns.length+5) 5) ns.length fuel s cursor)
      (effect oracle x (c.countdown i) cursor a) (cursor+(c.countdown i).length) := by
  let n := ns.length
  induction i generalizing cursor s a with
  | zero =>
    let t := setSlot s (n+3) (some (.scalar (.flag false)))
    refine ⟨t,?_,base.slot _ (by omega),free.slot _ (by omega),Delta.slot s _ (by omega) (by omega)⟩
    rintro (_|f) enough
    · omega
    simp [loopBody,Dynamic.cmp_gt ⟨6,2⟩ idx,read_flag,Except.toOption,t,n,countdown]
  | succ k ih =>
    let t := compared (n+3) s
    let u := counted (n+4) k t
    let v := counted (n+2) k u
    have store : State ns v a := ((base.slot _ (by omega)).slot _ (by omega)).slot _ (by omega)
    have d : Delta n (n+2) (n+5) s v :=
      (Delta.slot s (.flag true) (by omega) (by omega)).trans
        ((Delta.slot t (.num .usize k) (by omega) (by omega)).trans
          (Delta.slot u (.num .usize k) (by omega) (by omega)))
    have available : Vacant v (n+5) c := free.keep fun j lo _ => d.off j (by omega) (by omega)
    have value := (d.off (n+1) (by omega) (by omega)).trans arg
    obtain ⟨w,run,arr,clear,frame⟩ := c.run_ok (src := n+2) (k := k) 5 oracle cursor store
      (if_pos rfl) value small (by omega) (by omega) (by omega) tiny ord (fit k (by omega)) available
    have next : w (n+2) = some (.num .usize k) :=
      (frame.off _ (by omega) (by omega)).trans (if_pos rfl)
    obtain ⟨out,tail,last,vacant,final⟩ := ih (cursor+(c.attempts k).length) arr next
      ((frame.off _ (by omega) (by omega)).trans value) (fun j lt => fit j (by omega)) (by omega) clear
    rw [countdown,effect_append,List.length_append,← Nat.add_assoc]
    refine ⟨out,?_,last,vacant,(d.widen (by omega) (by omega)).trans
      ((frame.widen (by omega) (by omega)).trans final)⟩
    rintro (_|f) enough
    · omega
    dsimp only
    rw [loop_step _ _ _ idx (by omega)]
    dsimp only
    unfold v u t n at run
    rw [run]
    exact tail f (by omega)

theorem Code.recur_ok (cursor : Nat) (base : State ns s a)
    (idx : s ns.length = some (.num .usize i))
    (arg : s (ns.length+1) = some (.num .u8 x)) (small : Ty.u8.Fits x)
    (tiny : ∀ n ∈ ns, n ≤ 65535) (ord : c.Bounded ns.length)
    (fit : ∀ k < i, c.Fits ns k) (low : i < 2^64) (free : Vacant s (ns.length+4) c) :
    Complete ns s c (ns.length+4) i
      (fun fuel => recurse (c.run oracle ns.length (ns.length+3) (ns.length+4) 3)
        (recPlan ns.length) ns.length fuel s cursor)
      (effect oracle x (c.countdown i) cursor a) (cursor+(c.countdown i).length) := by
  let n := ns.length
  induction i generalizing cursor s a with
  | zero =>
    let t := setSlot s (n+2) (some (.scalar (.flag false)))
    refine ⟨t,?_,base.slot _ (by omega),free.slot _ (by omega),Delta.slot s _ (by omega) (by omega)⟩
    rintro (_|f) enough
    · omega
    simp [recurse,Dynamic.cmp_gt ⟨6,0⟩ idx,read_flag,Except.toOption,t,n,countdown]
  | succ k ih =>
    let t := compared (n+2) s
    let u := counted (n+3) k t
    have store : State ns u a := (base.slot _ (by omega)).slot _ (by omega)
    have d : Delta n (n+2) (n+4) s u :=
      (Delta.slot s (.flag true) (by omega) (by omega)).trans
        (Delta.slot t (.num .usize k) (by omega) (by omega))
    have available : Vacant u (n+4) c := free.keep fun j lo _ => d.off j (by omega) (by omega)
    have value := (d.off (n+1) (by omega) (by omega)).trans arg
    obtain ⟨v,run,arr,clear,frame⟩ := c.run_ok (src := n+3) (k := k) 3 oracle cursor store
      (if_pos rfl) value small (by omega) (by omega) (by omega) tiny ord (fit k (by omega)) available
    have next : v (n+3) = some (.num .usize k) :=
      (frame.off _ (by omega) (by omega)).trans (if_pos rfl)
    have stage := prepare_rec arr next ((frame.off _ (by omega) (by omega)).trans value)
    let b := effect oracle x (c.attempts k) cursor a
    let following := cursor+(c.attempts k).length
    obtain ⟨out,tail,last,_,_⟩ := ih following (arr.initial k x)
      (initial_count _ _ _ _) (initial_arg _ _ _ _) (fun j lt => fit j (by omega)) (by omega)
      (Vacant.of_empty fun _ _ => initial_free _ _ _ (by omega))
    let back := resumed n (effect oracle x (c.countdown k) following b) v
    have same (j : Nat) (pos : n ≤ j) : back j = v j := if_neg (by omega)
    have endFrame : Delta n (n+2) (n+4+c.slots) v back :=
      ⟨fun j pos _ => same j pos,fun j pos => .inl (same j pos)⟩
    rw [countdown,effect_append,List.length_append,← Nat.add_assoc]
    refine ⟨back,?_,last.resumed _,clear.keep (fun j lo _ => same j (by omega)),
      (d.widen (by omega) (by omega)).trans ((frame.widen (by omega) (by omega)).trans endFrame)⟩
    rintro (_|f) enough
    · omega
    dsimp only
    rw [rec_step _ _ _ _ idx (by omega)]
    have recCall := tail f (by omega)
    dsimp only [following] at recCall last
    unfold u t n at run
    simp only [run,stage,recCall,finish_rec v last,Bind.bind,Option.bind]
    rfl

end Makoto.S1.Forest
