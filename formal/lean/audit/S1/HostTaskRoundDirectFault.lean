import HostTaskRoundForced
import HostTaskRoundEnabled

/-! From the handoff a fault can occur exactly when some live
    dispatch after the forced setup reports that fault. Preserve the
    actual reason. Limits and invalid dispatches are both failures. -/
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

def Aligned (m : Mutex.Machine) (r : Mutex.Table) : Prop :=
  ∀ t, Tasks.Reachable m (.running r) (.running t) → Located m t

def Reported (m : Mutex.Machine) (r : Mutex.Table) (why : Raw.Full.Fault) : Prop :=
  ∃ t i tag q, Tasks.Reachable m (.running r) (.running t) ∧
    t.tasks.read i = some (.live tag q) ∧ m.dispatch q = .fault why

theorem Joint.reports (start : Joint r) (rules : Setup p worker m)
    (aligned : Aligned m r) :
    Tasks.Reachable m (.running r) (.fault why) ↔ Reported m r why := by
  constructor
  · intro path
    cases path with
    | step prior move =>
      cases move with
      | schedule live fire =>
        have inv := (start.tracked rules prior).1
        exact ⟨_,_,_,_,prior,live,
          explicitFault (rules.cells _).1 (aligned _ prior _ _ _ live) inv fire⟩
  · rintro ⟨t,i,tag,q,path,live,bad⟩
    have inv := (start.tracked rules path).1
    exact .step path ((inv.fault_iff rules (aligned _ path)).mpr ⟨i,tag,q,live,bad⟩)

theorem handoffFault (setup : install p a worker q = some r)
    (aligned : Aligned (scheduled p a worker) r) :
    Tasks.Reachable (scheduled p a worker) (Tasks.initial 10 q) (.fault why) ↔
      Reported (scheduled p a worker) r why := by
  obtain ⟨path,start,_⟩ := installed setup
  rw [← start.reports provisionSetup aligned]
  refine ⟨fun hit => ?_,Growth.append path.reached⟩
  rcases afterSetup setup hit with ⟨_,_,bad,_⟩ | rest
  · contradiction
  exact rest

theorem handoffEnabled (setup : install p a worker q = some r)
    (aligned : Aligned (scheduled p a worker) r)
    (path : Tasks.Reachable (scheduled p a worker) (Tasks.initial 10 q) (.running t)) :
    ∃ out, Tasks.Step (scheduled p a worker) (.running t) out := by
  rcases afterSetup setup path with ⟨mid,next,eq,unique⟩ | rest
  · cases eq
    exact ⟨_,(unique _).mpr rfl⟩
  have live := ((installed setup).2.1.tracked provisionSetup rest).1
  exact live.moves provisionSetup (aligned _ rest)


#print axioms Joint.reports
#print axioms handoffFault
#print axioms handoffEnabled
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
