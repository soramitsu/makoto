import HostMixedShutdownWorkerExitResume

/-! The canonical evaluation follows the returned service, testing
    either the true outer-loop exit or the next receive header. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Workers
open Mutex.Accept
open Duration.SharedEntry (Retirement)
variable {i tag n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {q w c : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {r t : Mutex.Table} {d : Raw.Budget} {y : Int}

open Duration.SharedEntry
variable {f g frame sender : Func} {decl : Out} {body : EchoStart.Body}
    {sp : Span} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {loc : Nat → Span} {ops : EchoCounter.Site → Stmt} {x : Int} {z : Mutex.Start}


variable {a : Store} {got sent : Int} {ticks : Nat} {stop : Bool}

theorem afterLock (ok : Walk.Exit.checked p = true)
    (h : Walk.Layout p g body sp worker x y w)
    (child : Child.Dispatch p g body z worker duo x y q w)
    (words : Walk.Exit.Counts a got sent) (fit : typed p g a = true)
    (flag : a.locals[18]? = some (bit stop))
    (room : ticks+27 ≤ worker.steps) (depth : 4 ≤ worker.depth)
    (later : evaluate p worker y (Walk.Exit.destination w x body a ticks stop) = true) :
    evaluate p worker y (Walk.Exit.locked w x body a ticks) = true := by
  obtain ⟨n,hit⟩ := evaluated.mp later
  simp only [accepts,Option.any_eq_true,Prod.exists] at hit
  obtain ⟨value,locks,path,good⟩ := hit
  have step := Walk.Exit.longest (Walk.Exit.code h.point ok) h child words fit flag room depth path
  exact evaluated.mpr ⟨n+1,(Option.any_eq_true ..).mpr ⟨_,step,good⟩⟩

#print axioms afterLock
end Workers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
