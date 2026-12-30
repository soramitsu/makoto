import HostTypedExitSettle

/-! Apply the exit result to each real handoff and each finite
    prefix with a zero-valued terminal step. -/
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
namespace ExitFrames

open Makoto.S1.Cooperative.Network
open Passage.Frontier
open HostReserve.VC (actual)
variable {p : Schema.Program} {worker caller : Raw.Budget}
    {level minimum slice : Nat} {m : Mutex.Machine} {o : Heap.Oracle}
    {obs target : Machine.Obs} {x y : Node obs} {pick : Profiles.Policy}
    {a : HostReserve.VC.Input} {bs : List UInt8} {ids : List Nat} {fid : Nat}
    {drivers : Coverage.Drivers}

variable {tape : Machine.Tape obs}


theorem liftedSource (source : echo bs = some p)
    (accepted : Observation.accepts p = true) (ok : Publication.checked p worker slice = true)
    (id : a.fid = 10) (args : a.args = []) (deep : 1 < a.budget.depth)
    (room : a.next ≤ x.data.next) (hit : Dispatch.read bs (actual a o tape) = .handoff x) :
    let d := Workers.Frames.scheduled p pick minimum slice worker obs a
    Outcome p (Constructor.machine p a.budget o d) x := by
  have mapped := SharedFrames.project (Transcript.checked source).1 accepted hit
  apply (shifted room).mpr
  apply (lifted (closure accepted {a with next := 0})).mpr
  simp only [reference,Interrupt.serviceAt,Interrupt.through]
  exact handoff (req := Observation.retape emptyObs (Offset.origin (actual a o tape)))
    (service := Both.fromPolicy pick {a with next := 0}) (minimum := minimum)
    source ok id args deep rfl mapped


def After (bs : List UInt8) (p : Schema.Program) (drivers : Coverage.Drivers)
    (fid : Nat) :=
  ∀ (next : Nat) (input : Calls.Oracle) (b : Raw.Budget) (obs : Machine.Obs)
      world fuel oracle (tape : Machine.Tape obs),
    let a : HostReserve.VC.Input := ⟨fid,[],b,fuel,next,world,input⟩
    ∀ x, Dispatch.read bs (actual a oracle tape) = .handoff x →
      let m := Constructor.machine p b oracle (drivers obs a)
      fid = 10 ∧ ∀ r, Tasks.Reachable m (Tasks.initial fid x) (.running r) →
        Tasks.Step m (.running r) (.exit (number 0 .U8)) →
          ∃ q s, r.tasks.read 1 = some (.live 10 q) ∧ Settlement p r q s

theorem noHandoff (proof : Typed.Clock.Package.Main bs p [] drivers fid) :
    After bs p drivers fid := by
  obtain ⟨_,_,_,_,_,_,_,_,checked⟩ := proof
  intro next input b obs world fuel oracle tape a v hit
  have classified := ((checked next input).1 b obs world fuel oracle tape).2.1
  unfold Typed.Clock.Package.Classified at classified
  rw [hit] at classified
  exact False.elim (List.not_mem_nil classified.1)


theorem mixed (source : echo bs = some p)
    (accepted : Observation.accepts p = true) (ok : Publication.checked p worker slice = true)
    (proof : Typed.Clock.Package.Main bs p ids (Workers.Frames.scheduled p pick minimum slice worker) 10)
    (parents : ListenerFrames.After bs p (Workers.Frames.scheduled p pick minimum slice worker) 10)
    (shared : SharedFrames.After bs p (Workers.Frames.scheduled p pick minimum slice worker) 10) :
    After bs p (Workers.Frames.scheduled p pick minimum slice worker) 10 := by
  obtain ⟨cert,_,_,_,slot,_,_,_,checked⟩ := proof
  obtain ⟨meaning,_⟩ := cert.2.1
  letI : Meaning := meaning
  intro next input b obs world fuel oracle tape a v hit
  have classified := ((checked next input).1 b obs world fuel oracle tape).2.1
  unfold Typed.Clock.Package.Classified at classified
  rw [hit] at classified
  obtain ⟨_,_,_,_,_,opening,inv,_⟩ := classified
  have deep := SharedFrames.depth (a := a) source ok rfl rfl slot opening.depth hit
  have good := liftedSource (a := a) (pick := pick) (minimum := minimum)
    source accepted ok rfl rfl deep inv.cursor hit
  refine ⟨rfl,?_⟩
  intro r run done
  have linked := (shared next input b obs world fuel oracle tape v hit).2.2
  obtain ⟨_,q,parent,_⟩ := (parents next input b obs world fuel oracle tape v hit).2 _ run
  obtain ⟨s,record⟩ := settle good linked run parent done
  exact ⟨q,s,parent,record⟩

#print axioms liftedSource
#print axioms noHandoff
#print axioms mixed
end ExitFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
