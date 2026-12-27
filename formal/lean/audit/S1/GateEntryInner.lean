import GateEntrySafe

/-! Lift each typed ordinary segment into the suspended caller on
    the actual tape. An empty input list excludes host transitions. -/
namespace Makoto.S1.GateRaw.Entry
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def inside {obs : Obs} (p : Schema.Program) (h : Func) (mp : Spans)
    (n : Nat) (Q : Post obs) (c : Cursor) (s : Machine.Memory obs) : Prop :=
  Check p h n Q (Raw.Nesting.lift false (up mp) c) (Machine.Nest.lift parent s)

def after {obs : Obs} (p : Schema.Program) (h : Func) (mp : Spans)
    (n : Nat) (Q : Post obs) (c : Cursor) (s : Machine.Memory obs) : Answer → Prop
  | none => inside p h mp n Q c s
  | some v => ∃ z, Calls.answer p (Calls.Nest.join parent s.calls) s.calls.live.store v =
      .ok {data := z} ∧ Calls.shape p z = true ∧
      Check p h n Q (Raw.Nesting.resume (up mp) c.ticks) {s with calls := z}

variable {p : Schema.Program} {f g h : Func} {sp gp mp : Spans} {x : Int}
  {obs : Obs} {w : World} {tape : Machine.Tape obs}

variable {Q : Post obs} {c z : Cursor} {s t : Machine.Memory obs}
  {adv : Raw.Advice} {v : Answer} {n : Nat}

theorem inner (m : Main p f h mp)
    (act : effectAt Raw.source (Machine.engine obs) p f s c.live.stack = .ok ⟨t,adv,v⟩)
    (ty : Calls.shape p t.calls = true) (ctrl : Advances p adv c z v)
    (post : after p h mp n Q z t v) : inside p h mp (n+1) Q c s := by
  have did := Machine.Nest.effect (g := h) parent act
  have step := ctrl (c.ticks+1) (Nat.lt_succ_self _)
  let budget : Raw.Budget := ⟨c.ticks+1,2⟩
  have st : (Raw.step Raw.source p budget adv c).status = GateRaw.status v := congrArg Prod.fst step
  have next : (Raw.step Raw.source p budget adv c).state = z := congrArg Prod.snd step
  unfold inside
  cases v with
  | none =>
    have shape := Calls.Nest.shaped parent (opening m 0).2.2 ty
    refine advance (b := Raw.Nesting.budget (up mp) budget) (adv := adv)
      (t := Machine.Nest.lift parent t) did shape rfl ?_ post
    simp [Raw.Nesting.step,Raw.Nesting.event,st,next,GateRaw.status]
  | some value =>
    obtain ⟨out,delivery,shape,done⟩ := post
    simp only [Machine.Nest.mapped,delivery] at did
    refine advance (b := Raw.Nesting.budget (up mp) budget) (adv := {})
      (t := {t with calls := out}) did shape rfl ?_ done
    have plain : adv = {} := Machine.Nest.advice act rfl
    subst adv
    simp [Raw.Nesting.step,Raw.Nesting.event,st,next,GateRaw.status]

theorem segment {a b : Node} (m : Main p f h mp) (hosts : Drive.bodyless p = true)
    (walk : Typed.Walk p f obs a b v) (noReplies : a.stream = []) :
    b.stream = [] ∧ (after p h mp n Q b.control (Drive.memory b tape) v →
      inside p h mp n Q a.control (Drive.memory a tape)) := by
  induction walk with
  | idle => exact ⟨noReplies,fun ok => ok⟩
  | ordinary act ty ctrl =>
    exact ⟨noReplies,fun post => keep (inner m (Drive.liftOrdinary hosts act tape) ty ctrl post)⟩
  | host => contradiction
  | thenDo _ _ left right =>
    obtain ⟨mid,a⟩ := left noReplies
    obtain ⟨last,b⟩ := right mid
    exact ⟨last,fun post => a (b post)⟩

end Makoto.S1.GateRaw.Entry
