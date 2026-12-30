import HostTaskRoundWorkerCut
import HostTaskWorkerReplay

/-! Bind the clock diagnosis to the actual selected row and launch
    budget. A paid source retry coexists with the original scheduler
    failure. No task, dispatch or safety rule changes. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs)
open Mutex.Accept.WorkerTurn (Mem)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {a : HostBox.Request emptyObs}
    {b big : Raw.Budget} {r t : Mutex.Table} {i : Nat} {q w : Mutex.Start}
    {z y : Raw.Config Raw.Window} {out final : Mem} {bs : List UInt8}

abbrev RetryResult := Mutex.Start × Raw.Config Raw.Window × Mem × Raw.Config Raw.Window × Mem

def selectedStop (p : Schema.Program) (a : HostBox.Request emptyObs) (b big : Raw.Budget)
    (t : Mutex.Table) (i : Nat) : Option RetryResult := do
  guard (i != 1)
  let some (.live 14 w) := t.tasks.read i | none
  let .fault .invalid := (scheduled p a b).dispatch w | none
  return (w,← restart p b big w)

structure SelectedStop (p : Schema.Program) (a : HostBox.Request emptyObs) (b big : Raw.Budget)
    (t : Mutex.Table) (i : Nat) (w : Mutex.Start) (z : Raw.Config Raw.Window)
    (out : Mem) (y : Raw.Config Raw.Window) (final : Mem) : Prop where
  other : i ≠ 1
  row : t.tasks.read i = some (.live 14 w)
  invalid : (scheduled p a b).dispatch w = .fault .invalid
  retry : Restarted p b big w z out y final

theorem selectedStopChecked (hit : selectedStop p a b big t i = some (w,z,out,y,final)) :
    SelectedStop p a b big t i w z out y final := by
  simp only [selectedStop,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,bne_iff_ne] at hit
  obtain ⟨_,other,hit⟩ := hit
  split at hit <;> try contradiction
  rename_i row
  split at hit <;> try contradiction
  rename_i invalid
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
  obtain ⟨_,again,rfl,rfl⟩ := hit
  exact ⟨other,row,invalid,restarted again⟩

theorem SelectedStop.fault (h : SelectedStop p a b big t i w z out y final) :
    Tasks.Fire (scheduled p a b) t i 14 ((scheduled p a b).dispatch w) (.fault .invalid) ∧
    Tasks.Step (scheduled p a b) (.running t) (.fault .invalid) := by
  have bad : Tasks.Fire (scheduled p a b) t i 14 ((scheduled p a b).dispatch w)
      (.fault .invalid) := by rw [h.invalid];exact .fault
  exact ⟨bad,.schedule h.row bad⟩

theorem SelectedStop.failed (h : SelectedStop p a b big t i w z out y final)
    (dec : Raw.decodeAll bs = some p)
    (boot : preparedEntry p a b = some (q,r))
    (path : Tasks.Reachable (scheduled p a b) (.running r) (.running t)) :
    Reported (scheduled p a b) r .invalid ∧
    Coverage.FailedRun bs p a (workerTail p a b) .invalid := by
  have bad : Reported (scheduled p a b) r .invalid := ⟨t,i,14,w,path,h.row,h.invalid⟩
  exact ⟨bad,bad.failed dec boot⟩

def firstStop (bs : List UInt8) (b big : Raw.Budget) :
    Option (Schema.Program × Mutex.Table × RetryResult) := do
  let p ← EchoLock.decode bs
  guard (p.package == "echo" && p.entry == some 10)
  let t ← runToWorker p b
  return (p,t,← selectedStop p byteInput b big t 2)

theorem firstStopChecked (hit : firstStop bs b big = some (p,t,w,z,out,y,final)) :
    Raw.decodeAll bs = some p ∧ p.package = "echo" ∧ p.entry = some 10 ∧
    SelectedStop p byteInput b big t 2 w z out y final ∧
    (∃ q, Dispatch.read bs byteInput = .handoff q ∧
      Tasks.Reachable (scheduled p byteInput b) (Tasks.initial byteInput.fid q) (.running t)) ∧
    Coverage.FailedRun bs p byteInput (workerTail p byteInput b) .invalid := by
  simp only [firstStop,EchoLock.decodeExact,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,beq_iff_eq,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
  obtain ⟨_,dec,_,⟨pkg,entry⟩,_,ran,_,hit,rfl,rfl,rfl⟩ := hit
  have stop := selectedStopChecked hit
  obtain ⟨⟨q,r⟩,boot,exec⟩ := Option.bind_eq_some_iff.mp ran
  have path := driven scheduledOps exec
  obtain ⟨fid,start,setup⟩ := atEntry boot
  have read : Dispatch.read bs byteInput = .handoff q := by
    simp only [Dispatch.read,EchoLock.decodeExact,dec,start]
  refine ⟨dec,pkg,entry,stop,⟨q,read,?_⟩,(stop.failed dec boot path).2⟩
  rw [fid]
  exact Growth.append (installed setup).1.reached path

theorem firstStopReplay (hit : firstStop bs b big = some (p,t,w,z,out,y,final)) :
    (∃ q, Dispatch.read bs byteInput = .handoff q ∧
      Tasks.Reachable (scheduled p byteInput b) (Tasks.initial byteInput.fid q) (.running t)) ∧
    t.tasks.read 2 = some (.live 14 w) ∧
    Tasks.Step (scheduled p byteInput b) (.running t) (.fault .invalid) ∧
    z.ticks = b.steps ∧ (Raw.step Raw.machine p b {} z).status = .abort .steps ∧
    b.depth = big.depth ∧ z.ticks < y.ticks ∧
    ∃ f n, p.fns[7]? = some f ∧
      Live Raw.machine Mutex.Accept.Continuous.eng p f b n w.ctrl w.data.host z out ∧
      Live Raw.machine Mutex.Accept.Continuous.eng p f big n w.ctrl w.data.host z out ∧
      Live Raw.machine Mutex.Accept.Continuous.eng p f big 1 z out y final ∧
      Live Raw.machine Mutex.Accept.Continuous.eng p f big (n+1) w.ctrl w.data.host y final := by
  obtain ⟨_,_,_,h,path,_⟩ := firstStopChecked hit
  obtain ⟨clock,_,abort,_,later,f,n,slot,live,_,again,moved,full⟩ := h.retry.replay
  exact ⟨path,h.row,h.fault.2,clock,abort,h.retry.stack,later,f,n,slot,live,again,moved,full⟩

#print axioms selectedStopChecked
#print axioms SelectedStop.fault
#print axioms SelectedStop.failed
#print axioms firstStopChecked
#print axioms firstStopReplay
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
