import HostMixedPollingTurns

/-! Close the entire all-error subcase. At every reachable
    prefix the next read is admitted and yields another retry.
    The proof does not suppose a last reply or a time bound
    across the whole lifetime of the service. -/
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

variable {s₀ : Mutex.Table} {v : Mutex.Start} {d : Mutex.Machine}

def Refused (v : Mutex.Start) (fd : Int) :=
  ∀ i, (v.data.host.tape i (EchoParent.acceptSite fd)).val.status < 0

def Continues (p : Schema.Program) (f : Func) (body : Raw.Block) (l : Raw.Loop)
    (fd : Int) (cap level minimum slice : Nat) (v : Mutex.Start) :=
  ∃ w, Response.attempt p level minimum slice v = some (true,w,answer v fd) ∧
    InLoop p f body l fd cap w

theorem InLoop.more (inLoop : InLoop p f body l fd cap v)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark)
    (wide : 11 ≤ slice) (failed : Refused v fd) :
    Continues p f body l fd cap level minimum slice v := by
  obtain ⟨w,hit,_,next⟩ := inLoop.step (level := level) (minimum := minimum)
    loop src (failed 0) wide
  exact ⟨w,hit,next⟩

theorem ongoing (root : Continues p f body l fd cap level minimum slice a)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark)
    (wide : 11 ≤ slice) (failed : Refused a fd)
    (chain : Response.Retry p level minimum slice t a n s₀ v) :
    Continues p f body l fd cap level minimum slice v := by
  induction chain with
  | first => exact root
  | more prior hit ih =>
    obtain ⟨w,h,next⟩ := ih
    rw [hit] at h
    cases h
    apply next.more loop src wide
    intro i
    have same := (prior.more hit).charged.2.2.2 i
    rw [same]
    exact failed _

theorem closed (root : Continues p f body l fd cap level minimum slice a)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark)
    (wide : 11 ≤ slice) (failed : Refused a fd) :
    Response.Ends p level minimum slice worker m d t a := by
  intro n s v path
  obtain ⟨_,hit,_⟩ := ongoing root loop src wide failed path
  simp [Response.Finish,hit]

#print axioms InLoop.more
#print axioms ongoing
#print axioms closed
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
