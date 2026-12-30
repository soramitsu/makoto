import HostTypedClock

/-! Read clock inputs from the active invocation. The status passed to
    the scheduler is also written to the actual signed destination. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock
open Schema HostLive
open Raw.Full (number)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C : Type} {obs : Machine.Obs} {cur : Raw.Cursor C}
    {p : Schema.Program} {f : Func} {b : Raw.Budget}
    {m : Machine.Memory obs} {d : Machine.Change obs} {q : Raw.Config C}
    {r : Reading}

def Reading.op : Reading → Op
  | .other => .ordinary
  | .steady _ => .steady
  | .sleep rel _ _ => .sleep rel

structure Valid (cur : Raw.Cursor C) (p : Schema.Program) (q : Raw.Config C)
    (m : Machine.Memory obs) (d : Machine.Change obs) (r : Reading) : Prop where
  cmd : command cur p q = r.op
  inner : r ≠ .other →
    d.result = none ∧ d.advice = {} ∧
    ∃ code next tail x g a, q.live.stack = .block code :: tail ∧
      cur.fetch code = some (x,next) ∧ Machine.check p m.calls x.kind = some (g,a) ∧
      r = sample a (m.tape 0 a).val.status ∧
      d.data.calls.live.store.locals[a.dst]? = some (number (m.tape 0 a).val.status .I64) ∧
      d.data.tape = Machine.tail m.tape

private theorem fromHost {code next : C} {tail : Raw.Spine C} {x : Stmt}
    {g : Func} {a : HostLive.Site}
    (top : q.live.stack = .block code :: tail) (found : cur.fetch code = some (x,next))
    (check : Machine.check p m.calls x.kind = some (g,a))
    (ok : Machine.perform p m x.kind = .ok d) :
    Valid cur p q m d (inspect cur p q m) := by
  have prep := (Machine.checked check).2.1
  have ready := prepared prep
  obtain ⟨args,kind,_⟩ := ready.arguments
  obtain ⟨decl,idx,sig,_⟩ := ready.signature
  obtain ⟨tag,body⟩ := HostSignatures.bodyless sig
  obtain ⟨t,u,done⟩ := Machine.admitted check m.tape m.world
  have wrote := (safe prep done).store.status
  have exactRun := Machine.host check done
  change Machine.perform p m x.kind = _ at exactRun
  rw [exactRun] at ok
  cases ok
  simp only [inspect,top,found,read,check]
  constructor
  · simp only [command,top,found,Option.map_some,Option.getD_some,Network.decode,kind,idx,tag,body]
    unfold sample
    cases a.op <;> rfl
  · intro _
    exact ⟨rfl,rfl,code,next,tail,x,g,a,top,found,check,rfl,wrote,rfl⟩

theorem valid (ok : Raw.Full.effectAt cur (Machine.engine obs) p f m q.live.stack = .ok d) :
    Valid cur p q m d (inspect cur p q m) := by
  cases top : q.live.stack with
  | nil => rw [top] at ok; contradiction
  | cons k tail =>
    cases k with
    | loop =>
      simp only [inspect,top]
      exact ⟨by simp [command,top,Reading.op],by simp⟩
    | block code =>
      simp only [top,Raw.Full.effectAt] at ok
      cases found : cur.fetch code with
      | none =>
        simp only [inspect,top,found]
        exact ⟨by simp [command,top,found,Reading.op],by simp⟩
      | some pair =>
        obtain ⟨x,next⟩ := pair
        rw [found] at ok
        have ok : Machine.perform p m x.kind = .ok d := ok
        cases check : Machine.check p m.calls x.kind with
        | some y => obtain ⟨g,a⟩ := y; exact fromHost top found check ok
        | none =>
          simp only [inspect,top,found,read,check]
          unfold Machine.perform at ok
          split at ok
          · rw [check] at ok; contradiction
          cases act : Raw.Full.Calls.perform p m.calls x.kind with
          | error => rw [act] at ok; contradiction
          | ok next =>
            have cmd := localIff.mp (plain cur p f) x m.calls next act
            exact ⟨by simp [command,top,found,cmd,Reading.op],by simp⟩

/-- Switching at a bodyless host call advances exactly the same cursor
    and counter as the local interpreter. Only the switch mark differs. -/
theorem Valid.switch (fact : Valid cur p q m d r) (clock : r ≠ .other)
    (free : Raw.Full.spent cur b q = false) :
    Raw.step cur p b {d.advice with switches := true} q =
      ⟨.yield,.switched,(Raw.step cur p b d.advice q).state⟩ := by
  obtain ⟨_,advice,code,next,tail,x,g,a,top,found,check,_⟩ := fact.inner clock
  obtain ⟨_,args,kind,decl,idx,body⟩ := Machine.called check
  have room : ¬q.ticks + 1 > b.steps := by
    simp only [Raw.Full.spent,top,found,Option.isSome_some,Bool.true_and,
      decide_eq_false_iff_not] at free
    omega
  simp only [Raw.step,top,Raw.dispatch,found,Raw.fetch,advice,Bool.and_false,
    Bool.false_eq_true,if_false,room,Raw.plan,kind,Raw.invoke,idx,body]
  rfl

#print axioms valid
#print axioms Valid.switch
end Makoto.S1.Cooperative.Network.Typed.Clock
