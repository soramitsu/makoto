import HostEchoListenEntry

/-! If the two configuration reads fail and listen returns an error,
    the Echo parent can finish before its first allocation. Keep the
    exact input and output of this branch separate from paths through
    a successful listen and the synchronization constructors. -/
namespace Makoto.S1.HostReserve.VC.Package.Echo.Parent.Listen
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

def budget (steps : Nat) : Raw.Budget := ⟨steps,3⟩
def input (steps fuel i : Nat) : Input := {root with budget := budget steps,fuel,next := i}
def reference (fd : Int) := actual root grant (inputsAt fd)

def failed (log : Log) (fd : Int) : Bool :=
  match log with
  | [(a,x),(b,y),(c,z)] =>
    decide (a.op = .EnvGet ∧ b.op = .EnvGet ∧ c.op = .Listen ∧
      x.status = -2 ∧ y.status = -2 ∧ z.status = fd ∧ fd < 0)
  | _ => false

def inspect (p : Schema.Program) (fd : Int) : Option Trace := do
  let f ← p.fns[10]?
  guard (p.entry == some 10 && f.params.isEmpty && f.requires.isEmpty && f.ensures.isEmpty)
  let c ← Raw.beginAt Raw.machine p 10
  let t ← Calls.prepare p f []
  let r ← walk p f (budget 27) 29 c (HostBox.start (reference fd) f t)
  guard (r.state.ticks == 27 && r.length == 29 && r.value == number 1 .U8 &&
    r.world.history.length == 3 && failed r.log fd)
  return r

def check (bs : List UInt8) (fd : Int) : Option (Schema.Program × Trace) := do
  let p ← EchoLock.decode bs
  let r ← inspect p fd
  return (p,r)

variable {p : Schema.Program} {r : Trace} {bs : List UInt8} {fd : Int}

structure Review (bs : List UInt8) (fd : Int) (p : Schema.Program) (r : Trace) : Prop where
  decoded : Raw.decodeAll bs = some p
  selected : p.entry = some 10
  entered : ∃ f c t, p.fns[10]? = some f ∧ f.params = [] ∧ f.requires = [] ∧ f.ensures = [] ∧
    Raw.beginAt Raw.machine p 10 = some c ∧ Calls.prepare p f [] = some t ∧
    walk p f (budget 27) 29 c (HostBox.start (reference fd) f t) = some r
  charges : r.state.ticks = 27 ∧ r.length = 29
  answer : r.value = number 1 .U8 ∧ r.world.history.length = 3
  transcript : ∃ a b c x y z, r.log = [(a,x),(b,y),(c,z)] ∧
    a.op = .EnvGet ∧ b.op = .EnvGet ∧ c.op = .Listen ∧
    x.status = -2 ∧ y.status = -2 ∧ z.status = fd ∧ fd < 0
  admitted : Matches r.log (inputsAt fd)

theorem reviewed (ok : check bs fd = some (p,r)) : Review bs fd p r := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨p,read,r,path,rfl,rfl⟩ := ok
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at path
  obtain ⟨f,fn,_,⟨⟨⟨entry,params⟩,pre⟩,post⟩,c,start,t,ready,r,ran,_,
    ⟨⟨⟨⟨time,len⟩,value⟩,history⟩,events⟩,rfl⟩ := path
  rw [EchoLock.decodeExact] at read
  refine ⟨read,entry,⟨f,c,t,fn,params,pre,post,start,ready,ran⟩,
    ⟨time,len⟩,⟨value,history⟩,?_,actualTrace ran⟩
  unfold failed at events
  split at events <;> try contradiction
  exact ⟨_,_,_,_,_,_,by assumption,of_decide_eq_true events⟩

def Complete [Goal.Meaning] (p : Schema.Program) (f : Func) (c : Ctrl) (t : Store)
    (a : HostBox.Request emptyObs) : HostBox.Result emptyObs → Prop
  | .rejected why .. => why = .limit ∧ (a.budget.steps < 27 ∨ a.fuel < 29)
  | .success out =>
    27 ≤ a.budget.steps ∧ 29 ≤ a.fuel ∧ out.state.ticks = 27 ∧ out.choices.length = 29 ∧
    out.value = number 1 .U8 ∧ out.memory.host.world.history.length = 3 ∧
    out.memory.next = a.next ∧ out.memory.stock = (HostBox.start a f t).stock ∧
    Raw.Full.Correct Raw.machine (HostReserve.engine emptyObs a.oracle) p f
      a.budget c (HostBox.start a f t) out ∧
    Raw.run Raw.source p a.budget (Raw.erase Raw.machine c) out.choices =
      (.returned,Raw.erase Raw.machine out.state) ∧
    Goal.Promises p f [] out.memory.host.calls.live.store out.value

theorem Review.contract [Goal.Meaning] (h : Review bs fd p r) :
    ∃ f c t, p.fns[10]? = some f ∧ Raw.beginAt Raw.machine p 10 = some c ∧
      Calls.prepare p f [] = some t ∧ Static.Admissible p f [] ∧ Goal.Requires p f [] ∧
      ∀ steps fuel i o, ∀ rs : Tape, Matches r.log rs →
        let a := actual (input steps fuel i) o rs
        Complete p f c t a (HostReserve.enter p a) := by
  obtain ⟨f,c,t,idx,params,pre,post,start,ready,ran⟩ := h.entered
  have good : Static.Admissible p f [] := by constructor <;> simp [params]
  have legal : Goal.Requires p f [] := by simp [Goal.Requires,Goal.Within,pre]
  have entry : Entry bs p f c t (reference fd) r := by
    refine ⟨h.decoded,idx,start,ready,Nat.succ_pos 2,29,?_⟩
    rw [h.charges.1]
    exact ran
  have promised : Goal.Promises p f [] r.calls.live.store r.value := by
    simp [Goal.Promises,Goal.Post,post]
  refine ⟨f,c,t,idx,start,ready,good,legal,?_⟩
  intro steps fuel i o rs same a
  have proof : Accepted p f c t r a (HostReserve.enter p a) :=
    entry.contract promised steps fuel i o rs same
  obtain ⟨replay,correct⟩ := proof
  cases result : HostReserve.enter p a with
  | rejected why site ticks =>
    rw [result] at replay
    simp only [MatchesRun,h.charges.1,h.charges.2] at replay
    exact replay
  | success out =>
    rw [result] at replay
    simp only [MatchesRun,h.charges.1,h.charges.2,h.answer.1] at replay
    obtain ⟨paid,enough,value,state,len,world,_,cursor,stock⟩ := replay
    exact ⟨paid,enough,by rw [state,h.charges.1],len,value,by rw [world,h.answer.2],
      cursor,stock,correct out result⟩

theorem fromBytes [Goal.Meaning] (ok : check bs fd = some (p,r)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ Review bs fd p r ∧
    ∃ f c t, p.fns[10]? = some f ∧ Raw.beginAt Raw.machine p 10 = some c ∧
      Calls.prepare p f [] = some t ∧ Static.Admissible p f [] ∧ Goal.Requires p f [] ∧
      ∀ steps fuel i o, ∀ rs : Tape, Matches r.log rs →
        let a := actual (input steps fuel i) o rs
        Complete p f c t a (HostReserve.enter p a) := by
  have h := reviewed ok
  exact ⟨Raw.uniqueAt h.decoded,h,h.contract⟩

#print axioms reviewed
#print axioms Review.contract
#print axioms fromBytes
end Makoto.S1.HostReserve.VC.Package.Echo.Parent.Listen
