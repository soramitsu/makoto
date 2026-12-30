import HostTypedRefusalJoint

/-! Project the certified driver back to the real handoff. Reachability
    is the only restriction on the listener's spawn site or peers. -/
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

open Makoto.S1.Cooperative.Network
open Passage.Frontier
open HostReserve.VC (actual)
variable {p : Schema.Program} {worker caller : Raw.Budget}
    {level minimum slice : Nat} {m : Mutex.Machine} {o : Heap.Oracle}
    {obs target : Machine.Obs} {x y : Node obs} {pick : Profiles.Policy}
    {a : HostReserve.VC.Input} {bs : List UInt8} {ids : List Nat} {fid : Nat}
    {drivers : Coverage.Drivers}

variable {base : Driver obs} {other : Driver target} {rename : Node obs → Node target}
    {r t : Pool obs}



theorem liftedSource (accepted : Observation.accepts p = true)
    (room : a.next ≤ x.data.next) :
    let d := Workers.Frames.scheduled p pick minimum slice worker obs a
    Covered p (Constructor.machine p a.budget o d) x := by
  apply (shifted room).mpr
  apply (lifted (closure accepted {a with next := 0})).mpr
  simp only [reference,Interrupt.serviceAt,Interrupt.through]
  exact driver

def After (bs : List UInt8) (p : Schema.Program) (drivers : Coverage.Drivers)
    (fid : Nat) (worker : Raw.Budget) :=
  ∀ (next : Nat) (input : Calls.Oracle) (b : Raw.Budget) (obs : Machine.Obs)
      world fuel oracle (tape : Machine.Tape obs),
    let a : HostReserve.VC.Input := ⟨fid,[],b,fuel,next,world,input⟩
    ∀ x, Dispatch.read bs (actual a oracle tape) = .handoff x →
      let m := Constructor.machine p b oracle (drivers obs a)
      fid = 10 ∧ ∀ r, Tasks.Reachable m (Tasks.initial fid x) (.running r) →
        ∀ q tag child resume, r.tasks.read 1 = some (.live fid q) →
          m.dispatch q = .spawn tag child resume →
            tag = 14 ∧ ∃ socket waiter, Cleanup p worker m r q child resume socket waiter

theorem noHandoff (proof : Typed.Clock.Package.Main bs p [] drivers fid) :
    After bs p drivers fid worker := by
  obtain ⟨_,_,_,_,_,_,_,_,checked⟩ := proof
  intro next input b obs world fuel oracle tape a v hit
  have classified := ((checked next input).1 b obs world fuel oracle tape).2.1
  unfold Typed.Clock.Package.Classified at classified
  rw [hit] at classified
  exact False.elim (List.not_mem_nil classified.1)


theorem mixed (accepted : Observation.accepts p = true)
    (proof : Typed.Clock.Package.Main bs p ids (Workers.Frames.scheduled p pick minimum slice worker) 10)
    (frames : Workers.Frames.After bs p (Workers.Frames.scheduled p pick minimum slice worker) 10 worker)
    (shared : SharedFrames.After bs p (Workers.Frames.scheduled p pick minimum slice worker) 10) :
    After bs p (Workers.Frames.scheduled p pick minimum slice worker) 10 worker := by
  obtain ⟨_,_,_,_,_,_,_,_,checked⟩ := proof
  intro next input b obs world fuel oracle tape a v hit
  have classified := ((checked next input).1 b obs world fuel oracle tape).2.1
  unfold Typed.Clock.Package.Classified at classified
  rw [hit] at classified
  obtain ⟨_,_,_,_,_,_,inv,_⟩ := classified
  refine ⟨rfl,?_⟩
  intro r run q tag child resume parent dispatch
  have good := liftedSource (a := a) (pick := pick) (minimum := minimum) (slice := slice)
    (worker := worker) (o := oracle) accepted inv.cursor _ run q parent
  rw [dispatch] at good
  obtain ⟨rfl,x,y,cap⟩ := good
  have linked := (shared next input b obs world fuel oracle tape v hit).2.2
  have all := (frames next input b obs world fuel oracle tape v hit).2
  exact ⟨rfl,x,y,cleanup cap all linked run parent dispatch⟩

#print axioms liftedSource
#print axioms noHandoff
#print axioms mixed
end RefusalFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
