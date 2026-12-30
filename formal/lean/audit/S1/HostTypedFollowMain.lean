import HostTypedFollowTransport

/-! Relate the all-schedules worker result to the very node dispatched
    by main, using its checked allocation cursor and fault exclusion. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept Mutex.Accept.Continuous
open Mutex.Accept.WorkerTurn (Config Mem)
namespace Workers.Frames

variable {p : Schema.Program} {worker caller : Raw.Budget} {q v w : Mutex.Start} {f : Func}
    {n i j tag level minimum slice : Nat} {r t : Mutex.Table} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs} {o : Heap.Oracle}

open Makoto.S1.Cooperative.Network
open Passage.Frontier
open HostReserve.VC (actual)
variable {obs : Machine.Obs} {x : Node obs} {pick : Profiles.Policy}
    {a : HostReserve.VC.Input} {bs : List UInt8} {ids : List Nat} {fid : Nat}
    {drivers : Coverage.Drivers}

abbrev scheduled (p : Schema.Program) (pick : Profiles.Policy)
    (minimum slice : Nat) (worker : Raw.Budget) :=
  Offset.relative (Observation.family (reference p pick minimum slice worker))

theorem liftedSource (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (ok : Observation.accepts p = true) (room : a.next ≤ x.data.next) :
    let d := scheduled p pick minimum slice worker obs a
    let m := Constructor.machine p a.budget o d
    Safe m x → All p worker m x := by
  apply (shifted room).mpr
  apply (lifted (closure ok {a with next := 0})).mpr
  simp only [reference,Interrupt.serviceAt,Interrupt.through]
  exact protect (source code entry)

def After (bs : List UInt8) (p : Schema.Program) (drivers : Coverage.Drivers) (fid : Nat)
    (worker : Raw.Budget) :=
  ∀ (next : Nat) (input : Calls.Oracle) (b : Raw.Budget) (obs : Machine.Obs)
      world fuel oracle (tape : Machine.Tape obs),
    let a : HostReserve.VC.Input := ⟨fid,[],b,fuel,next,world,input⟩
    ∀ x, Dispatch.read bs (actual a oracle tape) = .handoff x →
      fid = 10 ∧ All p worker (Constructor.machine p b oracle (drivers obs a)) x

theorem ordinary (proof : Typed.Clock.Package.Main bs p [] drivers fid) :
    After bs p drivers fid worker := by
  obtain ⟨_,_,_,_,_,_,_,_,checked⟩ := proof
  intro next input b obs world fuel oracle tape a v hit
  have classified := ((checked next input).1 b obs world fuel oracle tape).2.1
  unfold Typed.Clock.Package.Classified at classified
  rw [hit] at classified
  exact False.elim (List.not_mem_nil classified.1)

theorem mixed (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (ok : Observation.accepts p = true)
    (proof : Typed.Clock.Package.Main bs p ids (scheduled p pick minimum slice worker) 10) :
    After bs p (scheduled p pick minimum slice worker) 10 worker := by
  obtain ⟨_,_,_,_,_,_,_,_,checked⟩ := proof
  intro next input b obs world fuel oracle tape a v hit
  have classified := ((checked next input).1 b obs world fuel oracle tape).2.1
  unfold Typed.Clock.Package.Classified at classified
  rw [hit] at classified
  obtain ⟨_,_,_,_,_,_,inv,_,_,_,safe⟩ := classified
  refine ⟨rfl,liftedSource (a := a) code entry ok inv.cursor ?_⟩
  intro fault
  exact safe _ fault .invalid rfl

#print axioms liftedSource
#print axioms ordinary
#print axioms mixed
end Workers.Frames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
