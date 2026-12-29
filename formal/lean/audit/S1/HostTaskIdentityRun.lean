import HostTaskIdentityDriver

/-! Induction over actual scheduler choices, including the parent
    continuation and fresh child in a single successful grant. -/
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

variable {xs : List (Nat × Mutex.Act)}

abbrev Threads := Tasks.Table (Tasks.Thread Mutex.Start Raw.Full.Value)

def SlotMap (rows : Threads) : Prop :=
  ∀ i tag q, rows.read i = some (.live tag q) → MutexSlot q

def SlotDriver (m : Mutex.Machine) : Prop :=
  ∀ q, MutexSlot q → PreservesSlot (m.dispatch q)

theorem SlotMap.resume (old : SlotMap r.tasks) (held : MutexSlot q) :
    SlotMap (r.resume i tag q).tasks := by
  intro j ty w live
  by_cases same : j = i
  · simp [Tasks.Pool.resume,Tasks.Table.put,same] at live
    rw [← live.2]
    exact held
  exact old j ty w (by simpa [Tasks.Pool.resume,Tasks.Table.put,same] using live)

theorem SlotMap.push {rows : Threads} (old : SlotMap rows) (held : MutexSlot q) :
    SlotMap (rows.push (.live tag q)) := by
  intro j ty w live
  by_cases same : j = rows.next
  · simp [Tasks.Table.push,Tasks.Table.put,same] at live
    rw [← live.2]
    exact held
  exact old j ty w (by simpa [Tasks.Table.push,Tasks.Table.put,same] using live)

theorem SlotMap.fire (old : SlotMap r.tasks) (valid : PreservesSlot act)
    (hit : Tasks.Fire m r i tag act (.running t)) : SlotMap t.tasks := by
  cases hit with
  | next => exact old.resume valid
  | host | join | intoInner => contradiction
  | finish =>
    intro j ty w live
    by_cases same : j = i
    · simp [Tasks.Table.put,same] at live
    exact old j ty w (by simpa [Tasks.Table.put,same] using live)
  | spawnNo => exact old.resume (valid.2 none)
  | spawnYes => exact (old.resume (valid.2 (some r.tasks.next))).push valid.1
  | newCell => exact old.resume (valid r.cells.next)
  | @withLock _ _ _ _ _ _ x _ _ => exact old.resume (valid x)
  | @atomic _ _ op x _ =>
    cases op <;> try contradiction
    exact old.resume (valid x)

theorem Log.slots (path : Log m r xs t) (rules : SlotDriver m) (start : SlotMap r.tasks) :
    SlotMap t.tasks := by
  induction path with
  | start => exact start
  | record _ live fire ih => exact ih.fire (rules _ (ih _ _ _ live)) fire

theorem MutexSlot.handoff (start : Dispatch.start p a = .handoff q) : MutexSlot q := by
  obtain ⟨_,_,_,opening⟩ := Dispatch.handoff.mp start
  intro id read
  rw [opening.arrived.1.blank] at read
  contradiction

theorem slotsFromHandoff (start : Dispatch.start p a = .handoff c) (rules : SlotDriver m)
    (path : Tasks.Reachable m (Tasks.initial tag c) (.running t)) : SlotMap t.tasks := by
  have noneLive : SlotMap Tasks.Table.empty := by
    intro _ _ _ active
    contradiction
  obtain ⟨_,log⟩ := logExists path
  exact log.slots rules (noneLive.push (MutexSlot.handoff start))

theorem MutexSlot.lock (h : MutexSlot q) (source : Origin p worker q (.withLock id j call)) :
    id = 1 := by
  obtain ⟨_,d,inspect,rfl,_,_⟩ := source
  have atLock := Mutex.Accept.Continuous.reached inspect
  obtain ⟨_,_,_,_,_,_,_,captured,_⟩ := atLock.site
  have selected := (EchoLock.captured captured).2.2.1
  simp only [Mutex.Accept.Buffer.handles,atLock.held] at selected
  split at selected <;> try contradiction
  rename_i mu read
  cases selected
  exact h _ read

#print axioms SlotMap.fire
#print axioms Log.slots
#print axioms MutexSlot.handoff
#print axioms slotsFromHandoff
#print axioms MutexSlot.lock

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
