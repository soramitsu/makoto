import HostMixedPollingRejoined
import HostMixedPollingClose

/-! An accept never reads or writes the auxiliary frame. A
    prior error record survives the complete polling path. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (install eligible openAt receive send)
open EchoParent (SetupSpans testZero)
variable {p : Schema.Program} {f : Schema.Func}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n : Nat} {worker b : Raw.Budget} {o : Heap.Oracle}
    {a u : Mutex.Start} {t : Mutex.Table} {z : SetupSpans} {m : Mutex.Machine}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop}

namespace Polling
open Listener.Configured.Discovery (Lead stop one ordinary silentStep)
open Listener.Positive (steps)
variable {s : Store} {before after : Raw.Config Raw.Window} {i k : Nat}
    {ad : Raw.Advice} {tail : Raw.Spine Raw.Window} {first : Bool} {xs : List Nat}
open EchoParent (Spans onCode offCode doneCode retryCode acceptOp negative)
open EchoReceive (putOther bitLive bitFree numberLive numberFree)
variable {mark : Spans}
variable {arm1 arm2 inner : Raw.Block} {loc : Schema.Span} {value : Bool} {jSlot : Nat}


variable {hi lo : Schema.Span}
open Listener.Configured.Discovery (Path head)
open Relay.Entry.Suffix (seen)

variable {v w child : Mutex.Start} {status : Int} {base : Mutex.Machine}
open Listener.Configured (frame time)
open Worker.Joint.Single (cells)

variable {total : Nat} {rights : S1.Frame} {flag : Bool}

def carry (v : Mutex.Start) (rights : S1.Frame) := {v with aux := rights}

theorem carryStep (step : runPathAt b p f [i] v = some w) (rights : S1.Frame) :
    runPathAt b p f [i] (carry v rights) = some (carry w rights) := by
  rw [runPathAt] at step ⊢
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at step
  obtain ⟨_,start,step⟩ := step
  split at step <;> try contradiction
  rename_i d did
  simp only [Option.bind_eq_some_iff,Calls.guarded,runPathAt,Option.some.injEq] at step
  obtain ⟨_,valid,_,keep,rfl⟩ := step
  simp only [carry,start,did,valid,keep,guard,ite_true,Option.bind_eq_bind,
    Option.bind_some,Option.pure_def]
  rfl

theorem carryPath (path : Path p b f xs v w) (rights : S1.Frame) :
    Path p b f xs (carry v rights) (carry w rights) ∧
      seen b p f xs (carry v rights) = seen b p f xs v := by
  induction path with
  | last step final =>
    have now := carryStep step rights
    refine ⟨.last now final,?_⟩
    rw [(head now).2.2,(head step).2.2]
    rfl
  | more step next _ ih =>
    have now := carryStep step rights
    refine ⟨.more now next ih.1,?_⟩
    rw [(head now).2.2,(head step).2.2,ih.2]
    rfl

theorem carryRead (receive : Listener.Configured.receive p b v = some (flag,w,status))
    (rights : S1.Frame) :
    Listener.Configured.receive p b (carry v rights) = some (flag,carry w rights,status) := by
  obtain ⟨start,⟨f,xs,fn,len,path,a,r,log,op,record⟩,value,again,effect,spent⟩ :=
    Listener.Configured.Discovery.witness.mp receive
  obtain ⟨run,same⟩ := carryPath path rights
  exact Listener.Configured.Discovery.witness.mpr
    ⟨start,⟨f,xs,fn,len,run,a,r,same.trans log,op,record⟩,value,again,effect,spent⟩

#print axioms carryStep
#print axioms carryPath
#print axioms carryRead
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
