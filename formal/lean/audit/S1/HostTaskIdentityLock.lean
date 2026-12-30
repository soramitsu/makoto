import HostTaskIdentityRun
import HostTaskRoundEnabled

/-! All actual lock selections address the first cell. Neither
    a completed selection nor existence of a cell is assumed here. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Cycle (Stamp)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {m : Mutex.Machine} {r t u : Mutex.Table}
    {i j tag : Nat} {q w : Mutex.Start} {s : Stamp}
    {a : HostBox.Request emptyObs} {ds : Schedule}

variable {worker b : Raw.Budget} {o : Heap.Oracle} {act : Mutex.Act}
    {id : Nat} {c : Mutex.Start} {bs : List UInt8}
    {call : Tasks.Lock Mutex.Start Raw.Full.Value Raw.Full.Fault}

theorem SlotMap.located (slots : SlotMap t.tasks) (ops : CellOps p worker m) : Located m t := by
  intro i tag q live
  have source := (ops q).1
  generalize eq : m.dispatch q = act at source ⊢
  cases act <;> try trivial
  exact (slots i tag q live).lock source

theorem Located.address (location : Located m t) (live : t.tasks.read i = some (.live tag q))
    (lock : m.dispatch q = .withLock id j call) : id = 1 := by
  have hit := location i tag q live
  rw [lock] at hit
  exact hit

theorem initialLocated (start : Dispatch.start p a = .handoff c) (fid : a.fid = 10)
    (path : Tasks.Reachable (scheduled p a worker) (Tasks.initial 10 c) (.running t)) :
    Located (scheduled p a worker) t := by
  rw [← fid] at path
  exact (slotsFromHandoff start (fun _ h => h.scheduled) path).located scheduledOps

theorem initialLock (start : Dispatch.start p a = .handoff c) (fid : a.fid = 10)
    (path : Tasks.Reachable (scheduled p a worker) (Tasks.initial 10 c) (.running t))
    (live : t.tasks.read i = some (.live tag q))
    (lock : (scheduled p a worker).dispatch q = .withLock id j call) : id = 1 :=
  (initialLocated start fid path).address live lock

theorem launchLocated (ok : launch p a worker = some r)
    (path : Tasks.Reachable (scheduled p a worker) (.running r) (.running t)) :
    Located (scheduled p a worker) t := by
  obtain ⟨_,z,f,c,st,entry,setup⟩ := launched ok
  have start := Dispatch.handoff.mpr ⟨f,c,st,entry⟩
  exact (slotsFromHandoff start (fun _ h => h.scheduled) (Growth.append setup path)).located
    scheduledOps

theorem launchLock (ok : launch p a worker = some r)
    (path : Tasks.Reachable (scheduled p a worker) (.running r) (.running t))
    (live : t.tasks.read i = some (.live tag q))
    (lock : (scheduled p a worker).dispatch q = .withLock id j call) : id = 1 :=
  (launchLocated ok path).address live lock

theorem releaseLocated (ok : release bs a ds = some (p,r))
    (path : Tasks.Reachable (fullDriver p a) (.running r) (.running t)) :
    Located (fullDriver p a) t := by
  obtain ⟨z,f,c,st,_,entry,setup,trace⟩ := (complete ok).2.1.entry
  have start := Dispatch.handoff.mpr ⟨f,c,st,entry⟩
  have all := Growth.append (Growth.append setup trace.endpoints.2.2.1) path
  exact (slotsFromHandoff start (fun _ h => h.full) all).located original

theorem releaseLock (ok : release bs a ds = some (p,r))
    (path : Tasks.Reachable (fullDriver p a) (.running r) (.running t))
    (live : t.tasks.read i = some (.live tag q))
    (lock : (fullDriver p a).dispatch q = .withLock id j call) : id = 1 :=
  (releaseLocated ok path).address live lock

#print axioms SlotMap.located
#print axioms Located.address
#print axioms initialLocated
#print axioms initialLock
#print axioms launchLocated
#print axioms launchLock
#print axioms releaseLocated
#print axioms releaseLock

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
