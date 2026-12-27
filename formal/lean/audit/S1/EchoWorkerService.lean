import EchoWorkerDispatch
import EchoBoundaries
import EchoStatsTestRun
import EchoCloseRun

/-! Locate the actual receive instructions and close suffix in the
    same worker as the projected calls. The original listener's poll
    and the close path must read the same atomic instruction table. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def together (bs : List UInt8) :=
  EchoProgram.boundaries bs && verify bs && EchoReceive.verifyBytes bs &&
    StatsTest.verifyBytes bs && EchoClose.verify bs

structure Service (p : Schema.Program) : Prop where
  boundaries : EchoProgram.Boundaries p
  test : ∃ f rows log c t, StatsTest.Evidence p f rows log c t
  sender : ∃ g code rows, SendRows.Certificate p 5 g code rows ∧
    EchoSend.Guarantee p g (Repeat.duration code + 1) ∧ Projected p g (Repeat.duration code + 1)
  worker : ∃ f loop span sp body a listener, Loop p f loop ∧ rounds f = true ∧
    EchoReceive.Site p f span ∧ EchoClose.Bundle p f sp body a ∧
    EchoCounter.Accepted.Linked p listener a

theorem service {bs : List UInt8} (ok : together bs = true) :
    ∃ p, (∀ q, Represents bs q ↔ q = p) ∧ Service p := by
  simp only [together,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨bounds,network⟩,call⟩,test⟩,exit⟩ := ok
  obtain ⟨p,same,base⟩ := EchoProgram.linked bounds
  obtain ⟨u,f,loop,g,code,rows,a,_,loopOk,limit,cert,projected⟩ := checked network
  have idu := (same u).mp ((a u).mpr rfl)
  subst u
  obtain ⟨v,h,_,_,b,sender,_,run⟩ := EchoSend.total
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp network).1).2
  have idv := (same v).mp ((b v).mpr rfl)
  subst v
  cases Option.some.inj (cert.fn.symm.trans sender.fn)
  cases Option.some.inj (cert.body.symm.trans sender.body)
  obtain ⟨r,_,c,k,span,recv⟩ := EchoReceive.fromBytes call
  have idr := (same r).mp ((c r).mpr rfl)
  subst r
  cases Option.some.inj (loopOk.worker.symm.trans recv.worker)
  obtain ⟨t,_,_,_,_,_,_,d,regression⟩ := StatsTest.checked test
  have idt := (same t).mp ((d t).mpr rfl)
  subst t
  obtain ⟨s,_,sp,body,events,_,e,close⟩ := EchoClose.checked exit
  have ids := (same s).mp ((e s).mpr rfl)
  subst s
  cases Option.some.inj (loopOk.worker.symm.trans close.worker)
  obtain ⟨listener,other,poll⟩ := base.listener
  cases Option.some.inj (close.locations.symm.trans poll.sites)
  exact ⟨p,same,base,⟨_,_,_,_,_,regression⟩,⟨_,_,_,cert,run,projected⟩,
    ⟨f,loop,span,sp,body,events,listener,loopOk,limit,recv,close,poll⟩⟩

#print axioms service
end Makoto.S1.HostLive.StaticFlow.Worker
