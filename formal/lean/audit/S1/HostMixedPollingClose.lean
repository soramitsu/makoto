import HostMixedPollingSent
import HostTaskReplyTurn

/-! Read the NetClose signature from the actual parent and
    close the socket just copied from the successful accept. -/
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

open Listener.Configured Listener.Configured.Reply

def closing (p : Schema.Program) :=
  EchoCounter.accepts p && p.fns[10]?.any fun f =>
    EchoParent.signature p f 28 .NetClose && EchoReceive.localType f 27 (.Int .I64) &&
    resultSlot f 40 && HostLive.independent f [.Value (.Copy 27)] 40 none &&
    Refusal.signedSlot f && Refusal.slots f

theorem Snapshot.close (h : Snapshot p f body l fd cap v status)
    (ok : closing p = true) (fresh : Blank (store v)) :
    Machine.check p v.data.host.calls Refusal.close = some (f,Refusal.socket status) := by
  simp only [closing,h.frame.caller.fn,Option.any_some,EchoParent.signature,Bool.and_eq_true,
    Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,⟨⟨⟨⟨⟨⟨g,found,⟨op,sig⟩,effects⟩,ty⟩,dst⟩,apart⟩,_⟩,_⟩⟩ := ok
  have prep : HostLive.prepare p f (store v) Refusal.close = some (Refusal.socket status) := by
    let xs : List Schema.Arg := [.Value (.Copy 27)]
    have args : xs.mapM (readArg p f (store v)) = some (Refusal.socket status).actuals := by
      simp only [xs,List.mapM_cons,EchoReceive.readWord ty h.socket h.signed p,List.mapM_nil]
      rfl
    have avail : HostLive.available (store v) 40 = true := by
      unfold HostLive.available
      rw [fresh 40 (by decide) (by decide)]
    have types : (Refusal.socket status).actuals.map Actual.param = HostSignatures.params .NetClose := rfl
    have out : selectOutput (Refusal.socket status).actuals = some (none,[]) := rfl
    unfold xs at args
    simp at effects
    simp [HostLive.prepare,HostLive.inspect,Refusal.close,found,op,sig,dst,avail,args,
      types,out,apart,HostLive.clear,h.live.tickets,guard]
    rw [if_pos effects]
    rfl
  unfold store at prep
  simp [Machine.check,h.frame.caller.active,h.frame.caller.fn,prep,Machine.writable,
    h.frame.caller.views,guard]

theorem Snapshot.inspect (h : Snapshot p f body l fd cap v status)
    (ok : closing p = true) (fresh : Blank (store v)) :
    Refusal.inspect p v = some (f,status) := by
  have check := h.close ok fresh
  simp only [closing,h.frame.caller.fn,Option.any_some,Bool.and_eq_true] at ok
  have held : v.aux 17 = some (.shared (.atomic 2)) := by rw [h.frame.held]; rfl
  have vacant : Cycle.vacantWord v = true := by
    simp only [Cycle.vacantWord,h.frame.held,h.live.tickets,fresh 42 (by decide) (by decide),
      fresh 43 (by decide) (by decide)]
    rfl
  have room : Refusal.writable (store v) = true := by
    simp [Refusal.writable,fresh 41 (by decide) (by decide),empty,Raw.Full.Value.owners,Raw.Full.Kind.owns]
  simp only [Refusal.inspect,ok.1,vacant,room,fresh 38 (by decide) (by decide),held,
    check,Refusal.socket,ok.2.1.2,beq_self_eq_true,Bool.and_self,guard,ite_true,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def]

#print axioms Snapshot.close
#print axioms Snapshot.inspect
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
