import HostTaskRoundLockSchedule

/-! Connect the first mutex to all subsequent running paths.
    The program in the result is uniquely decoded from the packet.
    This theorem requires neither a completed round nor a return. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Tasks.Selection (fork readCell readCell_iff)
open Cycle (Stamp)
variable {m : Mutex.Machine} {r t u : Mutex.Table} {yes charge : Bool}
    {q w : Mutex.Start} {s : Stamp} {misses : Nat}

open EchoLock (stats statsValue)
open EchoLock.Record (Word word recValue top)
open Mutex.Accept
variable {a : HostBox.Request emptyObs} {o : Heap.Oracle} {act : Mutex.Act}
    {worker : Raw.Budget} {id tag : Nat} {rx tx x y : Int} {d : Continuous.Lock}
    {call : Tasks.Lock Mutex.Start Raw.Full.Value Raw.Full.Fault}

variable {ds : Turns}

def launch (p : Schema.Program) (a : HostBox.Request emptyObs) (worker : Raw.Budget) :
    Option Mutex.Table := do
  guard (a.fid == 10)
  let .handoff q := Dispatch.start p a | none
  initialized (scheduled p a worker) q

def checkTurns (bs : List UInt8) (a : HostBox.Request emptyObs) (worker : Raw.Budget)
    (ds : Turns) : Option (Schema.Program × Mutex.Table) := do
  let p ← EchoLock.decode bs
  guard (p.package == "echo" && p.entry == some 10)
  let r ← launch p a worker
  return (p,← drive p worker (scheduled p a worker) r ds)

theorem launched (ok : launch p a worker = some r) :
    Statistics r 0 0 ∧ ∃ q f c st, Opening p a q f c st ∧
      Tasks.Reachable (scheduled p a worker) (Tasks.initial a.fid q) (.running r) := by
  simp only [launch,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,beq_iff_eq] at ok
  obtain ⟨_,id,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i q enter
  obtain ⟨g,c,s,opening⟩ := Dispatch.handoff.mp enter
  obtain ⟨run,inv⟩ := initializedStats ok
  exact ⟨inv,q,g,c,s,opening,by rw [id];exact run⟩

theorem checkedTurns (ok : checkTurns bs a worker ds = some (p,t)) :
    (∀ z, Raw.Represents bs z ↔ z = p) ∧
    ∃ r, launch p a worker = some r ∧
      Tasks.Reachable (scheduled p a worker) (.running r) (.running t) := by
  simp only [checkTurns,EchoLock.decodeExact,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,dec,_,_,r,start,_,done,rfl,rfl⟩ := ok
  exact ⟨Raw.uniqueAt dec,r,start,driven scheduledOps done⟩

theorem statisticsFromBytes (ok : checkTurns bs a worker ds = some (p,t))
    (rest : Tasks.Reachable (scheduled p a worker) (.running t) (.running u)) :
    (∀ z, Raw.Represents bs z ↔ z = p) ∧
    (∃ q f c st, Opening p a q f c st ∧
      Reach p f a (workerTail p a worker) (origin a f c st) (.jobs (.running u))) ∧
    ∃ rx tx x y, Statistics t rx tx ∧ Statistics u x y ∧ rx ≤ x ∧ tx ≤ y ∧ y ≤ x ∧
      ∀ log, Log (scheduled p a worker) t log u →
        Updates p worker (scheduled p a worker) t rx tx log u x y := by
  obtain ⟨repr,r,first,path⟩ := checkedTurns ok
  obtain ⟨inv,q,g,c,st,opening,start⟩ := launched first
  obtain ⟨rx,tx,mid,_⟩ := inv.preserved scheduledOps path
  obtain ⟨x,y,last,up,more,le,events⟩ := mid.preserved scheduledOps rest
  exact ⟨repr,⟨q,g,c,st,opening,opening.runs (Growth.append start (Growth.append path rest))⟩,
    rx,tx,x,y,mid,last,up,more,le,events⟩


#print axioms launched
#print axioms checkedTurns
#print axioms statisticsFromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
