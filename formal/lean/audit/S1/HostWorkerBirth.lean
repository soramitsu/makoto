import HostWorkerUniversal
import HostTaskClockSpawn

/-! Recover the two absent handles from the actual Relay.run, both
    on the first successful socket and at each repeated launch. The
    classifier depends only on the decoded entry control, not the tape. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {q v : Start} {m : Mutex.Machine}
    {r t u : Table} {i tag j n : Nat}

open Constructor Entry Dispatch.Rules.Levels Coverage
variable {c : Start} {o : Heap.Oracle} {s : Cycle.Stamp}

def clearEntry (p : Schema.Program) : Bool :=
  (Raw.beginAt Raw.machine p 14).any fun ctrl =>
    ctrl.live.fid == 14 && (do
      let .block w :: _ := ctrl.live.stack | none
      let (stmt,_) ← Raw.machine.fetch w
      Constructor.instruction stmt).isNone

structure Fresh (p : Schema.Program) (c : Start) : Prop where
  start : Raw.beginAt Raw.machine p 14 = some c.ctrl
  tick : c.ctrl.ticks = 0
  held : c.aux 1 = some (.shared (.mutex 1))
  left : c.aux 9 = none
  right : c.aux 14 = none

theorem Fresh.initial (ready : Fresh p c) (code : clearEntry p = true) :
    c.ctrl.live.fid = 14 ∧ current c = none := by
  simp [clearEntry,ready.start,current] at code ⊢
  exact code

theorem freshSocket (ok : Relay.Entry.Socket.offer p o q = some (v,c)) : Fresh p c := by
  obtain ⟨start,tick,held,_⟩ := Dispatch.Rules.Levels.Rounds.firstBorn ok
  simp only [Relay.Entry.Socket.offer,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Calls.guarded,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,sent,rfl,rfl⟩ := ok
  simp only [Relay.run,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at sent
  obtain ⟨_,_,_,_,_,_,sent⟩ := sent
  split at sent <;> try contradiction
  cases sent
  exact ⟨start,tick,held,rfl,rfl⟩

theorem freshLaunch (ok : Cycle.Launch p b q s v c) : Fresh p c := by
  obtain ⟨start,tick,held,_⟩ := ok.child
  obtain ⟨_,_,_,_,_,sent⟩ := ok.copies
  simp only [Relay.run,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at sent
  obtain ⟨_,_,_,_,_,_,sent⟩ := sent
  split at sent <;> try contradiction
  cases sent
  exact ⟨start,tick,held,rfl,rfl⟩

#print axioms Fresh.initial
#print axioms freshSocket
#print axioms freshLaunch

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
