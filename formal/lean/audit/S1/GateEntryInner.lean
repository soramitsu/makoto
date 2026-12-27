import GateEntrySafe

/-! Run each typed ordinary segment alone or under its caller on
    the actual tape. An empty input list excludes host transitions. -/
namespace Makoto.S1.GateRaw.Entry
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

inductive Mode (p : Schema.Program) (f : Func) where
  | direct
  | nested {h : Func} {mp : Spans} (m : Main p f h mp)

variable {p : Schema.Program} {f g h : Func} {sp gp mp : Spans} {x : Int}
  {obs : Obs} {w : World} {tape : Machine.Tape obs}

def inside (mode : Mode p f) (n : Nat) (Q : Post obs) (c : Cursor)
    (s : Machine.Memory obs) : Prop :=
  match mode with
  | .direct => Check 2 p f n Q c s
  | .nested (h := h) (mp := mp) _ =>
    Check 3 p h n Q (Raw.Nesting.lift false (up mp) c) (Machine.Nest.lift parent s)

def after (mode : Mode p f) (n : Nat) (Q : Post obs) (c : Cursor) (s : Machine.Memory obs) :
    Answer → Prop
  | none => inside mode n Q c s
  | some v => match mode with
    | .direct => Calls.finish p s.calls v = true ∧ Q s v
    | .nested (h := h) (mp := mp) _ => ∃ z,
      Calls.answer p (Calls.Nest.join parent s.calls) s.calls.live.store v = .ok {data := z} ∧
      Calls.shape p z = true ∧ Check 3 p h n Q (Raw.Nesting.resume (up mp) c.ticks) {s with calls := z}

variable {Q R : Post obs} {c z : Cursor} {s t : Machine.Memory obs}
  {adv : Raw.Advice} {v : Answer} {n : Nat} {mode : Mode p f}

theorem inside.keep (ok : inside mode (n+1) Q c s) : inside mode n Q c s := by
  cases mode <;> exact Entry.keep ok

theorem inside.imp (ok : inside mode n Q c s) (more : ∀ a v, Q a v → R a v) :
    inside mode n R c s := by
  cases mode <;> simp only [inside] at ok ⊢ <;>
    exact fun steps fuel room => (ok steps fuel room).imp more

theorem inner (mode : Mode p f)
    (act : effectAt Raw.source (Machine.engine obs) p f s c.live.stack = .ok ⟨t,adv,v⟩)
    (ty : Calls.shape p t.calls = true) (ctrl : Advances p adv c z v)
    (post : after mode n Q z t v) : inside mode (n+1) Q c s := by
  have step := ctrl (c.ticks+1) (Nat.lt_succ_self _)
  let budget : Raw.Budget := ⟨c.ticks+1,2⟩
  have st : (Raw.step Raw.source p budget adv c).status = GateRaw.status v := congrArg Prod.fst step
  have next : (Raw.step Raw.source p budget adv c).state = z := congrArg Prod.snd step
  cases mode with
  | direct =>
    cases v with
    | none => exact advance (b := budget) act ty rfl ⟨st,next⟩ post
    | some value =>
      have shape : (Machine.engine obs).shape p f t = true := ty
      have finish : (Machine.engine obs).finish p f t value = true := post.1
      have status : (Raw.step Raw.source p budget adv c).status = .returned := st
      have ran : drive Raw.source (Machine.engine obs) p f budget 1 c s =
          .success ⟨z,t,value,[adv],[t]⟩ := by
        rw [drive]
        simp only [unspent (.inr status),Bool.false_eq_true,ite_false,act,shape,ite_true,status,
          next,finish]
      exact fromRun ran post.2 _
  | @nested h mp m =>
    have did := Machine.Nest.effect (g := h) parent act
    simp only [inside] at *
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

theorem segment {a b : Node} (mode : Mode p f) (hosts : Drive.bodyless p = true)
    (walk : Typed.Walk p f obs a b v) (noReplies : a.stream = []) :
    b.stream = [] ∧ (after mode n Q b.control (Drive.memory b tape) v →
      inside mode n Q a.control (Drive.memory a tape)) := by
  induction walk with
  | idle => exact ⟨noReplies,fun ok => ok⟩
  | ordinary act ty ctrl =>
    exact ⟨noReplies,fun post => inside.keep (inner mode (Drive.liftOrdinary hosts act tape) ty ctrl post)⟩
  | host => contradiction
  | thenDo _ _ left right =>
    obtain ⟨mid,a⟩ := left noReplies
    obtain ⟨last,b⟩ := right mid
    exact ⟨last,fun post => a (b post)⟩

end Makoto.S1.GateRaw.Entry
