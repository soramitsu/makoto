import HostTypedDurationSharp
import HostTypedDurationSafe

/-! Match every request at the actual handoff, with no restriction
    on the allocation oracle, input observations or caller budget. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept Mutex.Accept.Continuous
namespace Deadlines
open Makoto.S1.Cooperative.Network
open Passage.Frontier
open HostReserve.VC (actual)
variable {p : Schema.Program} {worker caller : Raw.Budget}
    {level minimum slice : Nat} {m : Mutex.Machine} {o : Heap.Oracle}
    {obs : Machine.Obs} {x : Node obs} {pick : Profiles.Policy}
    {a : HostReserve.VC.Input} {bs : List UInt8} {ids : List Nat} {fid : Nat}
    {drivers : Coverage.Drivers} {test : Raw.Full.Value → Prop}

def After (bs : List UInt8) (p : Schema.Program) (drivers : Coverage.Drivers)
    (fid : Nat) :=
  ∀ (next : Nat) (input : Calls.Oracle) (b : Raw.Budget) (obs : Machine.Obs)
      world fuel oracle (tape : Machine.Tape obs),
    let a : HostReserve.VC.Input := ⟨fid,[],b,fuel,next,world,input⟩
    ∀ x, Dispatch.read bs (actual a oracle tape) = .handoff x →
      let m := Constructor.machine p b oracle (drivers obs a)
      fid = 10 ∧ ∃ f, p.fns[fid]? = some f ∧
        Tasks.Duration.Complete m (Returns p f) (Tasks.initial fid x)

theorem ordinary (proof : Typed.Clock.Package.Main bs p [] drivers fid) :
    After bs p drivers fid := by
  obtain ⟨_,_,_,_,_,_,_,_,checked⟩ := proof
  intro next input b obs world fuel oracle tape a v hit
  have classified := ((checked next input).1 b obs world fuel oracle tape).2.1
  unfold Typed.Clock.Package.Classified at classified
  rw [hit] at classified
  exact False.elim (List.not_mem_nil classified.1)

theorem mixed (ok : Observation.accepts p = true)
    (proof : Typed.Clock.Package.Main bs p ids (Workers.Frames.scheduled p pick minimum slice worker) 10) :
    After bs p (Workers.Frames.scheduled p pick minimum slice worker) 10 := by
  obtain ⟨source,_,f,_,idx,_,_,_,checked⟩ := proof
  intro next input b obs world fuel oracle tape a v hit
  obtain ⟨_,classified,safe⟩ := (checked next input).1 b obs world fuel oracle tape
  unfold Typed.Clock.Package.Classified at classified
  rw [hit] at classified
  obtain ⟨_,_,_,_,_,_,inv,_⟩ := classified
  have choice := actualChoice (a := a) (x := v) (test := Returns p f) (pick := pick)
    (o := oracle) (minimum := minimum) (slice := slice) (worker := worker) ok inv.cursor
  have legal := guarded (f := f) (req := actual a oracle tape) (p := p) (ids := ids)
    (d := Workers.Frames.scheduled p pick minimum slice worker obs a)
    rfl hit safe source.2.1
  exact ⟨rfl,f,idx,Tasks.Duration.complete legal choice⟩

#print axioms ordinary
#print axioms mixed
end Deadlines
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
