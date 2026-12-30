import HostMixedPollingSendCount

/-! A later close can overwrite a prior close status. Its
    prepared argument is the most recently accepted socket. -/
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

namespace WaitingFork

open Listener.Configured.Reply

theorem close (h : WaitingFork p f body l fd cap total v status)
    (ok : closing p = true) (spare : Spare v) :
    Machine.check p v.data.host.calls Refusal.close = some (f,Refusal.socket status) := by
  simp only [closing,h.actual.caller.fn,Option.any_some,EchoParent.signature,Bool.and_eq_true,
    Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,⟨⟨⟨⟨⟨⟨g,found,⟨op,sig⟩,effects⟩,ty⟩,dst⟩,apart⟩,_⟩,_⟩⟩ := ok
  have prep : HostLive.prepare p f (store v) Refusal.close = some (Refusal.socket status) := by
    let xs : List Schema.Arg := [.Value (.Copy 27)]
    have args : xs.mapM (readArg p f (store v)) = some (Refusal.socket status).actuals := by
      simp only [xs,List.mapM_cons,EchoReceive.readWord ty h.socket h.signed p,List.mapM_nil]
      rfl
    have avail := spare.close
    have types : (Refusal.socket status).actuals.map Actual.param = HostSignatures.params .NetClose := rfl
    have out : selectOutput (Refusal.socket status).actuals = some (none,[]) := rfl
    unfold xs at args
    simp at effects
    simp [HostLive.prepare,HostLive.inspect,Refusal.close,found,op,sig,dst,avail,args,
      types,out,apart,HostLive.clear,h.live.tickets,guard]
    rw [if_pos effects]
    rfl
  unfold store at prep
  simp [Machine.check,h.actual.caller.active,h.actual.caller.fn,prep,Machine.writable,
    h.actual.caller.views,guard]

theorem inspect (h : WaitingFork p f body l fd cap total v status)
    (ok : closing p = true) (spare : Spare v) :
    Refusal.inspect p v = some (f,status) := by
  have check := h.close ok spare
  simp only [closing,h.actual.caller.fn,Option.any_some,Bool.and_eq_true] at ok
  have held : v.aux 17 = some (.shared (.atomic 2)) := by
    rcases h.held with held | held <;> rw [held] <;> rfl
  simp only [Refusal.inspect,ok.1,spare.words,spare.save,spare.record,held,
    check,Refusal.socket,ok.2.1.2,beq_self_eq_true,Bool.and_self,guard,ite_true,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def]

#print axioms close
#print axioms inspect
end WaitingFork
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
