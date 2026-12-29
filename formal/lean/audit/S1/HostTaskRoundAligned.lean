import HostTaskRoundWitness
import HostTaskIdentityLock

/-! The actual slot inherited by every live continuation
    resolves the lock premise. All scheduler states have a move until
    exit or fault. Keep the precise source of each fault. -/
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

variable {why : Raw.Full.Fault}

theorem alignedEntry (boot : preparedEntry p a worker = some (q,r)) :
    Aligned (scheduled p a worker) r := by
  obtain ⟨fid,start,setup⟩ := atEntry boot
  intro t path
  exact initialLocated start fid (Growth.append (installed setup).1.reached path)

theorem everySelection (boot : preparedEntry p a worker = some (q,r))
    (run : Tasks.Reachable (scheduled p a worker) (.running r) (.running t)) :
    Joint t ∧ Suffix p (scheduled p a worker) r t ∧
      (∀ i tag w, t.tasks.read i = some (.live tag w) →
        ∃ out, Tasks.Fire (scheduled p a worker) t i tag
          ((scheduled p a worker).dispatch w) out) ∧
      ∀ log, Log (scheduled p a worker) r log t → Counter t (tally log) := by
  obtain ⟨_,_,setup⟩ := atEntry boot
  obtain ⟨_,joint,zero⟩ := installed setup
  obtain ⟨final,steps,counters⟩ := joint.tracked provisionSetup run
  refine ⟨final,steps,fun _ _ _ live => final.enabled provisionSetup (alignedEntry boot _ run) live,
    fun log traced => ?_⟩
  simpa only [Nat.zero_add] using counters log traced 0 zero

theorem exactFault (boot : preparedEntry p a worker = some (q,r)) :
    Tasks.Reachable (scheduled p a worker) (Tasks.initial a.fid q) (.fault why) ↔
      Reported (scheduled p a worker) r why := by
  rw [(atEntry boot).1]
  exact handoffFault (atEntry boot).2.2 (alignedEntry boot)

theorem noDeadlock (boot : preparedEntry p a worker = some (q,r))
    (path : Tasks.Reachable (scheduled p a worker) (Tasks.initial a.fid q) (.running t)) :
    ∃ out, Tasks.Step (scheduled p a worker) (.running t) out := by
  rw [(atEntry boot).1] at path
  exact handoffEnabled (atEntry boot).2.2 (alignedEntry boot) path

theorem exactService [Meaning] (packet : Coverage.Transcript.echo bs = some p)
    (boot : preparedEntry p a worker = some (q,r)) (slot : p.fns[10]? = some f) :
    Service.Correct p a f (workerTail p a worker) (Dispatch.read bs a) ↔
      ∀ why, ¬ Reported (scheduled p a worker) r why := by
  obtain ⟨fid,start,setup⟩ := atEntry boot
  obtain ⟨dec,_,shape⟩ := Coverage.Transcript.checked packet
  obtain ⟨_,_,_,empty,_⟩ := Coverage.Transcript.shape shape slot
  obtain ⟨g,c,st,opening⟩ := Dispatch.handoff.mp start
  have atF := opening.function
  rw [fid] at atF
  cases Option.some.inj (slot.symm.trans atF)
  have read : Dispatch.read bs a = .handoff q := by
    simp only [Dispatch.read,EchoLock.decodeExact,dec,start]
  rw [read]
  exact service_iff opening fid empty setup (alignedEntry boot)


#print axioms alignedEntry
#print axioms everySelection
#print axioms exactFault
#print axioms noDeadlock
#print axioms exactService
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
