import HostTaskRoundSafety
import HostMixedWindows

/-! Use the same decoded packet for the declaration transcript
    and scheduler. A live dispatch fault after initialization rules
    out both the mixed package claim and its proof obligations. -/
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

open HostReserve.VC (actual)
variable {drivers : Coverage.Drivers} {input : HostReserve.VC.Input}
    {why : Raw.Full.Fault} {tape : Machine.Tape emptyObs}

def preparedEntry (p : Schema.Program) (a : HostBox.Request emptyObs) (worker : Raw.Budget) :
    Option (Mutex.Start × Mutex.Table) := do
  guard (a.fid == 10)
  let .handoff q := Dispatch.start p a | none
  return (q,← install p a worker q)

theorem atEntry (ok : preparedEntry p a worker = some (q,r)) :
    a.fid = 10 ∧ Dispatch.start p a = .handoff q ∧ install p a worker q = some r := by
  simp only [preparedEntry,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,beq_iff_eq] at ok
  obtain ⟨_,id,ok⟩ := ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,installed,rfl,rfl⟩ := ok
  exact ⟨id,by assumption,installed⟩

theorem Reported.failed (bad : Reported (scheduled p a worker) r why)
    (dec : Raw.decodeAll bs = some p)
    (boot : preparedEntry p a worker = some (q,r)) :
    Coverage.FailedRun bs p a (workerTail p a worker) why := by
  obtain ⟨fid,atStart,setup⟩ := atEntry boot
  have read : Dispatch.read bs a = .handoff q := by
    simp only [Dispatch.read,EchoLock.decodeExact,dec,atStart]
  obtain ⟨t,i,tag,z,path,live,stop⟩ := bad
  apply Coverage.failedAction read _ live stop
  rw [fid]
  exact Growth.append (installed setup).1.reached path

theorem cannotCertify (packet : Coverage.Transcript.echo bs = some p)
    (fid : input.fid = 10) (args : input.args = []) (depth : 0 < input.budget.depth)
    (fail : Coverage.FailedRun bs p (actual input o tape) (drivers emptyObs input) why) :
    ¬ Coverage.Transcript.Certified bs p drivers ∧
    ¬ Coverage.Transcript.Obligations p drivers := by
  obtain ⟨dec,_,shape⟩ := Coverage.Transcript.checked packet
  have slot : ∃ f, p.fns[input.fid]? = some f := by
    rw [fid]
    unfold Coverage.Transcript.entryShape at shape
    cases eq : p.fns[10]? with
    | some v => exact ⟨v,rfl⟩
    | none => simp [eq] at shape
  obtain ⟨g,found⟩ := slot
  obtain ⟨_,params,req,_,⟨_,body⟩,_⟩ :=
    Coverage.Transcript.shape shape (show p.fns[10]? = some g by rwa [← fid])
  have legal : Static.Admissible p g input.args := by rw [args];constructor <;> simp [params]
  have denied : ¬ Coverage.Transcript.Certified bs p drivers := by
    rintro ⟨_,⟨meaning,follows⟩,runs⟩
    letI := meaning
    have pre : Requires p g input.args := by simp [Requires,Within,req,args]
    exact fail.notCovered found body legal pre depth ((runs meaning follows).2 input.next)
  exact ⟨denied,fun h => denied (Coverage.Transcript.correct dec h)⟩


#print axioms atEntry
#print axioms Reported.failed
#print axioms cannotCertify
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
