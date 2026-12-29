import HostCellEntryCount

/-! The released parent reaches the constructor after exactly 31
    ordinary steps. The 32nd step transfers control. The allocation
    oracle is arbitrary. Short runs end at the ordinary limit. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

open Mutex.Accept
open Mutex.Accept.Joined (Fixed Finishes)
open HostReserve.VC.Package.Echo.Parent (emptyObs root)

variable {rest after : Driver obs} {j : Nat} {u : HostBox.Memory obs} {z : Raw.Config Raw.Window}

variable {chain : Mutex.Chain} {tape : Race.Tape} {r : Mutex.Table} {x : Choices.State}
    {m : Mutex.Machine}

open Mutex.Accept.Nested.After.Minimum

theorem exactOpening (dec : Decision.inspect bs = some (p,chain))
    (checked : Echo.check p chain = true) (verified : Prefix.verified p = true)
    (len : Joined.tight p 31 = true) (slot : p.fns[10]? = some f)
    (start : Raw.beginAt Raw.machine p 10 = some c) (frame : Calls.prepare p f [] = some t) :
    Opening p (original o) chain.first.before f c t ∧
    Live Raw.machine (Mutex.generic o) p f root.budget 31 c (HostBox.start (original o) f t)
      chain.first.before.ctrl chain.first.before.data := by
  let tape := (original o).tape
  let m := Race.system p tape o
  have entry := (opened (o := o) (m := m) (tape := tape) dec checked len slot start frame).1
  have fixed := Joined.timed (tape := tape) (o := o) dec len slot start frame
  have done := Joined.scheduled (f := f) (tape := tape) (o := o) dec verified
  obtain ⟨g,z,u,fn,init,prepare,all⟩ := (Joined.reached dec).state
  cases Option.some.inj (fn.symm.trans slot)
  cases Option.some.inj (init.symm.trans start)
  cases Option.some.inj (prepare.symm.trans frame)
  obtain ⟨k,_,path⟩ := (all o).trace
  have time := entry.arrived.1.time
  have last := (Joined.switch (all o)).2
  have number := exactCount fixed path time last done
  obtain rfl : k = 31 := by omega
  exact ⟨entry,path⟩

theorem fuel (ok : qualify bs = some (p,chain)) (o : Heap.Oracle) :
    (∀ n, arrivesAt p (original o) n ↔ 32 ≤ n) ∧
    (∀ n, n < 32 → ∃ i ticks,
      HostReserve.enter p (refuel (original o) n) = .rejected .limit i ticks) ∧
    ∀ f c t, p.fns[10]? = some f → Raw.beginAt Raw.machine p 10 = some c →
      Calls.prepare p f [] = some t →
      ∀ m tape, Fixed (run p f o m tape) 32 (6,origin (original o) f c t)
        (6,.jobs (.running chain.firstPool)) := by
  simp only [qualify,Joined.timedVerify,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,⟨_,_,accepted,_,len,rfl,rfl⟩,_,checked,rfl,rfl⟩ := ok
  obtain ⟨dec,_,verified,_⟩ := Joined.extract accepted
  obtain ⟨f,c,t,slot,start,frame,_⟩ := (Joined.reached dec).state
  obtain ⟨entry,path⟩ := exactOpening (o := o) dec checked verified len slot start frame
  have lt : 31 < (original o).fuel := by change 31 < 64; decide
  refine ⟨fun _ => (exactFuel entry lt path).1,fun n low => (exactFuel (n := n) entry lt path).2 (by omega),?_⟩
  intro g z u fn init prepare m tape
  cases Option.some.inj (slot.symm.trans fn)
  cases Option.some.inj (start.symm.trans init)
  cases Option.some.inj (frame.symm.trans prepare)
  exact untilSwitch entry.arrived.1 lt path

#print axioms exactOpening
#print axioms fuel

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
