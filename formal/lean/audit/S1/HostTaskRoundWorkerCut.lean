import HostTaskRoundWitness

/-! Drive the decoded entry to the first worker read. A real
    worker refusal after the four forced setup steps rules out
    every family using that driver on this request. -/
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

def oneByte : Machine.Tape emptyObs := fun i a =>
  if i < 4 then Growth.input.tape i a
  else
    let r : Host.Reply := if i == 4 then ⟨1,List.replicate 4096 10⟩ else ⟨0,[]⟩
    if ok : Host.Admitted emptyObs a.call a.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs a.call a.initial

def parentInput := {root with budget := {root.budget with steps := 300}}
abbrev byteInput := actual parentInput grant oneByte

def toWorker : Turns := List.replicate 3 (1,false) ++ [(1,true),(2,false)]

def runToWorker (p : Schema.Program) (worker : Raw.Budget) : Option Mutex.Table := do
  let (_,r) ← preparedEntry p byteInput worker
  drive p worker (scheduled p byteInput worker) r toWorker

def failedRead (p : Schema.Program) (worker : Raw.Budget) : Bool :=
  match runToWorker p worker with
  | some t =>
    match t.tasks.read 2 with
    | some (.live 14 w) =>
      match (scheduled p byteInput worker).dispatch w with
      | .fault .invalid => w.ctrl.live.fid == 7 && w.ctrl.ticks == 1 &&
          w.data.host.world.history.length == 4
      | _ => false
    | _ => false
  | none => false

theorem readFault (ok : failedRead p worker = true) :
    ∃ q r t w, preparedEntry p byteInput worker = some (q,r) ∧
      Tasks.Reachable (scheduled p byteInput worker) (.running r) (.running t) ∧
      t.tasks.read 2 = some (.live 14 w) ∧ w.ctrl.live.fid = 7 ∧ w.ctrl.ticks = 1 ∧
      w.data.host.world.history.length = 4 ∧
      Reported (scheduled p byteInput worker) r .invalid := by
  unfold failedRead at ok
  split at ok <;> try contradiction
  rename_i t run
  split at ok <;> try contradiction
  rename_i w live
  split at ok <;> try contradiction
  rename_i fault
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨q,r⟩,boot,hit⟩ := Option.bind_eq_some_iff.mp run
  have path := driven scheduledOps hit
  exact ⟨q,r,t,w,boot,path,live,ok.1.1,ok.1.2,ok.2,t,2,14,w,path,live,fault⟩

theorem excludesFamily (packet : Coverage.Transcript.echo bs = some p)
    (ok : failedRead p worker = true) (drivers : Coverage.Drivers)
    (uses : drivers emptyObs parentInput = workerTail p byteInput worker) :
    ¬ Coverage.Transcript.Certified bs p drivers ∧
    ¬ Coverage.Transcript.Obligations p drivers := by
  obtain ⟨_,_,_,_,boot,_,_,_,_,_,report⟩ := readFault ok
  apply cannotCertify (input := parentInput) (o := grant) (tape := oneByte)
    (why := .invalid) packet rfl rfl (by decide)
  rw [uses]
  exact report.failed (Coverage.Transcript.checked packet).1 boot


#print axioms readFault
#print axioms excludesFamily
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
