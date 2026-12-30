import HostTypedExit

/-! A temporary receives exactly the source wrapper. Moving it
    consumes that temporary and preserves every other local. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Mutex.Accept Mutex.Accept.Continuous
open Mutex (Start)
open Mutex.Accept.WorkerTurn (Config Mem)
namespace RefusalFrames

variable {p : Schema.Program} {worker caller : Raw.Budget} {b : Raw.Budget} {q v w u z : Mutex.Start} {f : Func}
    {n i j tag level minimum slice : Nat} {r t : Mutex.Table} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs} {o : Heap.Oracle}
variable {act : Mutex.Act} {xs : List Nat} {c : Config} {a : HostBox.Request emptyObs}


open SharedCells
variable {s t : S1.Frame} {src temp dst : Nat} {x : S1.Value}

theorem fetched {mode : Access}
    (ok : readSlot s i mode = some x) : s i = some x := by
  simp only [readSlot,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,read,_,_,rfl⟩ := ok
  exact read

theorem taken (hit : operand s (.move i) = some (x,t)) :
    s i = some x ∧ t = setSlot s i none := by
  simp only [operand,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_,seen,ok⟩ := hit
  split at ok <;> try contradiction
  cases ok
  exact ⟨fetched seen,rfl⟩

theorem duplicateAt
    (hit : duplicate o n src temp s = some (j,t)) :
    ∃ v, s src = some (.shared v) ∧ s temp = none ∧ j = n ∧
      t = setSlot s temp (some (.shared v)) := by
  simp only [duplicate,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,ok⟩ := hit
  split at ok <;> try contradiction
  rename_i v read
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.isNone_iff_eq_none] at ok
  obtain ⟨_,free,ok⟩ := ok
  simp only [Heap.run] at ok
  cases ok
  exact ⟨_,fetched read,free,rfl,rfl⟩

theorem copiedAt
    (hit : EchoShared.putCopy o n src temp dst s = some (j,t)) :
    ∃ v, s src = some (.shared v) ∧ s temp = none ∧ s dst = none ∧
      j = n ∧ t = setSlot s dst (some (.shared v)) := by
  simp only [EchoShared.putCopy,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Calls.guarded,Option.isNone_iff_eq_none,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at hit
  obtain ⟨_,_,dup,y,u,move,_,dest,rfl,rfl⟩ := hit
  obtain ⟨v,seen,tempFree,rfl,rfl⟩ := duplicateAt dup
  obtain ⟨same,rfl⟩ := taken move
  have restore : setSlot (setSlot s temp (some (.shared v))) temp none = s := by
    funext k
    by_cases eq : k = temp <;> simp [setSlot,eq,tempFree]
  rw [restore] at dest ⊢
  simp only [setSlot,if_true,Option.some.injEq] at same
  exact ⟨v,seen,tempFree,dest,rfl,by rw [same]⟩

#print axioms fetched
#print axioms taken
#print axioms duplicateAt
#print axioms copiedAt
end RefusalFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
