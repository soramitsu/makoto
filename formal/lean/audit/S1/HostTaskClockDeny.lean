import HostTaskClockDenyFrame

/-! Read the denial continuation once. Inspect the returned option,
    follow the release, identify the actual failed-spawn fetch-add,
    and locate the next copy from the resumed ordinary execution. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (root grant emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {q : Mutex.Start} {d : Request}
    {rest : Mutex.Machine} {why : Raw.Full.Fault} {drivers : Drivers}

open Mutex.Accept
variable {a : HostBox.Request emptyObs} {worker : Raw.Budget} {s : Setup}
    {x : Delivery} {u : Mutex.Start} {b : Raw.Budget} {n : Nat}

def Delivery.denied (x : Delivery) := Mutex.Accept.back x.issued none

def retry : Raw.Budget := {root.budget with steps := 83}
def retryStamp : Cycle.Stamp := ⟨1,1,0⟩

def plain (q : Mutex.Start) : Bool :=
  q.ctrl.live.fid == 10 && (q.aux 1).isNone && (q.aux 9).isNone && (q.aux 14).isNone &&
  (current q).isNone && spent Raw.machine root.budget q.ctrl && Again.handles q

structure Denial where
  reply : Mutex.Start
  closed : Mutex.Start
  charge : Again.Increment
  next : Mutex.Start

def resume (d : Again.Increment) := d.resume 42 (EchoCounter.word 0)
def Denial.after (y : Denial) := resume y.charge

def deny (p : Schema.Program) (a : HostBox.Request emptyObs) (s : Setup) (x : Delivery) :
    Option Denial := do
  guard (small p a s && s.count == EchoCounter.word 0 && socketSite p x.denied)
  let v ← Relay.Entry.Socket.convert p x.denied
  guard (v.ctrl.ticks == 64 && plain v)
  let some (none,t) := Again.release p v | none
  let d ← Again.increment p retry t
  let z := resume d
  guard (z.ctrl.ticks == 69 && plain z && Again.counted z)
  let u ← Again.nextCopy p retry z
  guard (u.ctrl.ticks == 83 && decide (Cycle.atCopy u = some retryStamp))
  return ⟨v,t,d,u⟩

structure Denied (bs : List UInt8) (p : Schema.Program) (a : HostBox.Request emptyObs)
    (s : Setup) (worker : Raw.Budget) (x : Delivery) (y : Denial) : Prop where
  prepared : Prepared bs p a s worker x
  fixed : x.issued.aux = Mutex.Accept.fixed
  zero : s.count = EchoCounter.word 0
  site : socketSite p x.denied = true
  converted : Relay.Entry.Socket.convert p x.denied = some y.reply
  received : y.reply.ctrl.ticks = 64 ∧ plain y.reply = true
  release : Again.release p y.reply = some (none,y.closed)
  debit : Again.increment p retry y.closed = some y.charge
  counted : y.after.ctrl.ticks = 69 ∧ plain y.after = true ∧ Again.counted y.after = true
  copy : Again.nextCopy p retry y.after = some y.next
  here : y.next.ctrl.ticks = 83
  stamp : Cycle.atCopy y.next = some retryStamp

variable {y : Denial}

theorem Prepared.denied (h : Prepared bs p a s worker x) (ok : deny p a s x = some y) :
    Denied bs p a s worker x y := by
  simp only [deny,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true,
    beq_iff_eq] at ok
  obtain ⟨_,⟨⟨size,zero⟩,site⟩,v,got,_,received,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i t answer
  simp only [Option.bind_eq_some_iff,Calls.guarded,decide_eq_true_eq,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨d,charge,_,⟨⟨cost,fresh⟩,read⟩,u,next,_,⟨here,stamp⟩,rfl⟩ := ok
  exact ⟨h,h.fixedSlots size,zero,site,got,received,answer,charge,⟨cost,fresh,read⟩,next,here,stamp⟩

theorem Denied.separate (h : Denied bs p a s worker x y) : Separate y.next := by
  have got := h.converted
  simp only [Relay.Entry.Socket.convert,Option.bind_eq_bind,Option.bind_eq_some_iff] at got
  obtain ⟨_,_,_,_,got⟩ := got
  split at got <;> try contradiction
  split at got <;> try contradiction
  change Post.initialPart p none x.denied = some y.reply at got
  have start : Post.working x.denied none = Post.issuedTo none := by
    unfold Post.working Delivery.denied Mutex.Accept.back
    rw [h.fixed]
    rfl
  simp only [Post.initialPart,start,(Post.splitAtLimit none).1,Option.bind_eq_bind,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at got
  obtain ⟨_,_,_,_,_,rfl,converted⟩ := got
  have frame : Post.working y.reply none = Post.atLimit none := by rw [← converted];rfl
  have ok := h.release
  simp only [Again.release,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,part,_,_,rfl,rfl⟩ := ok
  simp only [Post.extraPart,frame,(Post.splitAtLimit none).2,Option.bind_eq_bind,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.exists,Prod.mk.injEq] at part
  obtain ⟨_,_,_,_,_,_,⟨rfl,rfl⟩,_,_,same⟩ := part
  have endSlot : y.closed.aux = (Post.released none).slots := by rw [← same]
  obtain ⟨_,ne,path⟩ := Again.nextIff.mp h.copy
  exact (path.path ne).separated (j := none) ((Again.due h.debit).closed.same.trans endSlot)

#print axioms Prepared.denied
#print axioms Denied.separate
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
