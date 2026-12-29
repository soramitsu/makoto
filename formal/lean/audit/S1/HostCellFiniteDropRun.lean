import HostCellFiniteDropMachine

/-! Execute the four instructions at their original sites. The
    transition consumes the handle read from the current parent.
    The returned value comes from the ordinary host engine. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Joint
open Schema Raw.Full Raw.Full.Goal SharedCells HostReserve.VC.Package.Echo.Parent
open Retire (Cleared Resident Released Erased aligned afterCounter afterMutex residual)
open Owners (baseTable)
open Mutex.Lifetime.Retire (Cells erase)
open Ending (Ctrl)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {bs : List UInt8} {p : Schema.Program} {f : Func} {s : Chain} {z child g : Start}
    {a u v q w : Start} {r t : Table} {name : Nat → Nat} {b : Raw.Budget} {last : Ctrl}

open Mutex.Lifetime (owners)
open SharedHeap.Schedule (Aligned)
open Ending (here stepAt nextAt)

structure Run (p : Schema.Program) (b : Raw.Budget) (f : Func) (name : Nat → Nat)
    (r : Table) (q : Start) (last : Ctrl) : Prop where
  leave : move p b f name (beginAt name r q) = some (left b p name r q)
  counter : move p b f name (left b p name r q) = some (counterGone b p name r q)
  mutex : move p b f name (counterGone b p name r q) = some (vacant b p name r q)
  exit : finish p b (vacant b p name r q) = some (last,number 0 .U8)

theorem advances (old : Cleared p name r q) (endAt : Ending.EndedAt b p f q last)
    (go : Moves b p q last) : Run p b f name r q last := by
  have first : handle r.cells (q.aux 17) = some 2 := by
    rw [old.frame]
    change handle r.cells (some (.shared (.atomic 2))) = _
    rw [handle,old.counter]
    rfl
  have second : handle (r.cells.put 2 none) ((oneLeft b p q).aux 12) = some 1 := by
    have kept : (r.cells.put 2 none).read 1 = some ⟨.mutex,2,EchoLock.stats 0 0⟩ :=
      old.resident.mutex
    have live : (oneLeft b p q).aux 12 = some (.shared (.mutex 1)) := by
      simp only [oneLeft,clear,old.frame]; rfl
    rw [live,handle,kept]
    rfl
  obtain ⟨host,advice,res,good⟩ := endAt.answer
  have value : here (noRefs b p q).ctrl = some .success := endAt.value
  have lock : here (oneLeft b p q).ctrl = some (.drop 75 12) := endAt.lock
  have reply : HostLive.Machine.perform p (noRefs b p q).data.host
      (.Return (some (.Const (.Int "0" .U8)))) =
      .ok ⟨host,advice,some (number 0 .U8)⟩ := res
  constructor
  · simp [move,beginAt,endAt.leave,go.leave,left,nextAt,guard]
  · simp [move,left,endAt.counter,go.counter,endAt.atomic,first,old.released.counter,
      old.erased.counter,counterGone,oneLeft,guard]
    rfl
  · simp [move,counterGone,lock,go.mutex,endAt.mutex,second,old.released.mutex,
      old.erased.mutex,vacant,noRefs,guard]
    rfl
  · have empty : (Retire.afterMutex name).refs = [] := rfl
    simp [finish,vacant,value,empty,reply,good,go.result,go.final,guard]

#print axioms advances

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Joint
