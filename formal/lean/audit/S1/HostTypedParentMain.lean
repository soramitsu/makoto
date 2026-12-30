import HostTypedParentTransport

/-! Tie the preserved parent frame to the concrete grants before
    handoff. The post-handoff cursor may keep advancing. Neither the
    stock nor the original ownership inventory can change with it. -/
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
namespace ListenerFrames

open Makoto.S1.Cooperative.Network
open Passage.Frontier
open HostReserve.VC (actual)
variable {p : Schema.Program} {worker caller : Raw.Budget}
    {level minimum slice : Nat} {m : Mutex.Machine} {o : Heap.Oracle}
    {obs target : Machine.Obs} {x y : Node obs} {pick : Profiles.Policy}
    {a : HostReserve.VC.Input} {bs : List UInt8} {ids : List Nat} {fid : Nat}
    {drivers : Coverage.Drivers}

def Preserved (p : Schema.Program) (x y : Node obs) :=
  Calls.shape p y.data.host.calls = true ∧
  y.data.stock = x.data.stock ∧
  (Calls.engine.books y.data.host.calls).Perm (Calls.engine.books x.data.host.calls) ∧
  (Calls.engine.books y.data.host.calls ++ y.data.stock).Nodup

theorem initial {req : HostBox.Request obs} {f : Func} {c : Config} {s : Store}
    (entry : Entry.Opening p req x f c s) (proof : Ledger p x y) :
    Preserved p x y := by
  obtain ⟨_,_,_,path⟩ := entry.arrived
  have accounted := Typed.Clock.Prefix.accounted entry.depth entry.function
    entry.initial entry.prepared _ _ _ path
  refine ⟨proof.2.2 accounted.2.1.1,proof.1,proof.2.1,?_⟩
  rw [proof.1]
  exact (proof.2.1.append_right _).nodup_iff.mpr entry.owners.distinct

def After (bs : List UInt8) (p : Schema.Program) (drivers : Coverage.Drivers) (fid : Nat) :=
  ∀ (next : Nat) (input : Calls.Oracle) (b : Raw.Budget) (obs : Machine.Obs)
      world fuel oracle (tape : Machine.Tape obs),
    let a : HostReserve.VC.Input := ⟨fid,[],b,fuel,next,world,input⟩
    ∀ x, Dispatch.read bs (actual a oracle tape) = .handoff x →
      fid = 10 ∧ ∀ r, Tasks.Reachable (Constructor.machine p b oracle (drivers obs a))
        (Tasks.initial fid x) (.running r) →
        r.cells.Valid (fun _ c => Cell c) ∧
        ∃ y, r.tasks.read 1 = some (.live fid y) ∧ Preserved p x y

theorem noHandoff (proof : Typed.Clock.Package.Main bs p [] drivers fid) :
    After bs p drivers fid := by
  obtain ⟨_,_,_,_,_,_,_,_,checked⟩ := proof
  intro next input b obs world fuel oracle tape a v hit
  have classified := ((checked next input).1 b obs world fuel oracle tape).2.1
  unfold Typed.Clock.Package.Classified at classified
  rw [hit] at classified
  exact False.elim (List.not_mem_nil classified.1)

theorem mixed (ok : check p = true) (accepted : Observation.accepts p = true)
    (proof : Typed.Clock.Package.Main bs p ids
      (Workers.Frames.scheduled p pick minimum slice worker) 10) :
    After bs p (Workers.Frames.scheduled p pick minimum slice worker) 10 := by
  obtain ⟨_,_,_,_,_,_,_,_,checked⟩ := proof
  intro next input b obs world fuel oracle tape a v hit
  have classified := ((checked next input).1 b obs world fuel oracle tape).2.1
  unfold Typed.Clock.Package.Classified at classified
  rw [hit] at classified
  obtain ⟨_,_,_,_,_,opening,inv,_⟩ := classified
  refine ⟨rfl,?_⟩
  intro t run
  obtain ⟨cells,y,active,h⟩ := liftedSource (a := a) ok accepted inv.cursor t run
  exact ⟨cells,y,active,initial opening h⟩

#print axioms initial
#print axioms noHandoff
#print axioms mixed
end ListenerFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
