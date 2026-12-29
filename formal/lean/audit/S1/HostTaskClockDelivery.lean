import HostTaskClockSocket

/-! Decode one parent offer and the scheduler's fresh reply. Check
    the parent conversion and the actual worker closure entry at its
    own budget. This input does not include an assembled task table. -/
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
open Relay.Entry.Socket (offer convert)
variable {a : HostBox.Request emptyObs} {worker : Raw.Budget} {s : Setup} {n : Nat}

structure Delivery where
  issued : Mutex.Start
  child : Mutex.Start
  parent : Mutex.Start
  service : Mutex.Start

def Delivery.reply (d : Delivery) := Mutex.Accept.back d.issued (some 2)

def prepareDelivery (p : Schema.Program) (a : HostBox.Request emptyObs) (s : Setup)
    (worker : Raw.Budget) : Option Delivery := do
  guard (socketSite p s.launch)
  let (issued,c) ← offer p a.oracle s.launch
  let v := Mutex.Accept.back issued (some 2)
  guard (socketSite p v)
  let parent ← convert p v
  guard (parent.ctrl.ticks == 64 && parent.ctrl.live.fid == 10)
  guard (c.ctrl.live.fid == 14 && (current c).isNone && (c.aux 9).isNone && (c.aux 14).isNone)
  let service ← Rounds.provision p worker c
  guard (service.ctrl.live.fid == 7 && service.ctrl.ticks == 1)
  return ⟨issued,c,parent,service⟩

def delivery (bs : List UInt8) (a : HostBox.Request emptyObs) (worker : Raw.Budget) :
    Option (Schema.Program × Setup × Delivery) := do
  let (p,s) ← setup bs a
  return (p,s,← prepareDelivery p a s worker)

structure Prepared (bs : List UInt8) (p : Schema.Program) (a : HostBox.Request emptyObs)
    (s : Setup) (worker : Raw.Budget) (x : Delivery) : Prop where
  ready : Ready bs p a s
  atOffer : socketSite p s.launch = true
  issue : offer p a.oracle s.launch = some (x.issued,x.child)
  atReply : socketSite p x.reply = true
  reply : convert p x.reply = some x.parent
  returned : x.parent.ctrl.ticks = 64 ∧ x.parent.ctrl.live.fid = 10
  first : x.child.ctrl.live.fid = 14 ∧ current x.child = none
  plain : x.child.aux 9 = none ∧ x.child.aux 14 = none
  branch : Rounds.provision p worker x.child = some x.service
  run : x.service.ctrl.live.fid = 7 ∧ x.service.ctrl.ticks = 1

variable {x : Delivery}

theorem preparedDelivery (ok : delivery bs a worker = some (p,s,x)) :
    Prepared bs p a s worker x := by
  simp only [delivery,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Prod.exists,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,start,_,made,rfl,rfl,rfl⟩ := ok
  simp only [prepareDelivery,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Calls.guarded,Prod.exists,Option.some.injEq,Bool.and_eq_true,beq_iff_eq,
    Option.isNone_iff_eq_none] at made
  obtain ⟨_,before,z,c,issue,_,afterCall,v,got,_,parent,_,⟨⟨first,left⟩,right⟩,
    w,entry,_,run,rfl⟩ := made
  exact ⟨ready start,before,issue,afterCall,got,parent,first,⟨left,right⟩,entry,run⟩

theorem Prepared.cost (h : Prepared bs p a s worker x) : x.reply.ctrl.ticks = 62 := by
  obtain ⟨_,_,_,z,same,cost,_⟩ := firstOffer (b := a.budget) h.issue
  unfold Delivery.reply
  rw [same]
  exact cost.trans (congrArg (· + 5) h.ready.cost)

theorem Prepared.born (h : Prepared bs p a s worker x) :
    Rounds.Born p s.launch x.child := Rounds.firstBorn h.issue

theorem Prepared.workerStep (h : Prepared bs p a s worker x) (n : Nat) :
    (checkedMachine p (recap a n) worker).dispatch x.child = .next x.service ∧
    Passage p worker x.child.ctrl x.service.ctrl := by
  obtain ⟨_,tick,held,_⟩ := h.born
  obtain ⟨_,branch⟩ := Rounds.provisioned h.branch
  have workerCall := childCall branch
  refine ⟨?_,workerCall⟩
  have skip : Growth.admission p x.child = none := by simp [Growth.admission,h.first.1,guard]
  simp [checkedMachine,machine,driver,make,h.first.2,fallback,wrapper,
    unchanged (show x.child.ctrl.live.fid ≠ 10 by rw [h.first.1];decide),
    Rounds.workerTail,Echo.choices,h.plain.1,h.plain.2,Growth.connected,skip,
    Rounds.service,held,tick,h.branch]

#print axioms preparedDelivery
#print axioms Prepared.cost
#print axioms Prepared.born
#print axioms Prepared.workerStep
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
