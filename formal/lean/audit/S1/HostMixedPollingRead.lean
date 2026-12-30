import HostMixedPollingAccepted

/-! Every prefix of actual retries has another readable reply.
    This does not assume the arrival of a socket at any finite time. -/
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

variable {s₀ : Mutex.Table} {v : Mutex.Start}

def Valid (p : Schema.Program) (f : Func) (body : Raw.Block) (l : Raw.Loop)
    (fd : Int) (cap level minimum slice : Nat) (v : Mutex.Start) :=
  ∃ flag w, Response.attempt p level minimum slice v = some (flag,w,answer v fd) ∧
    if flag then InLoop p f body l fd cap w else Arrived p f body l fd cap w (answer v fd)

theorem InLoop.read (inLoop : InLoop p f body l fd cap v)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark) (ops : Tail f l hi lo)
    (wide : 14 ≤ slice) : Valid p f body l fd cap level minimum slice v := by
  by_cases failed : answer v fd < 0
  · obtain ⟨w,hit,_,valid⟩ := inLoop.step (level := level) (minimum := minimum)
      (slice := slice) loop src failed (by omega)
    exact ⟨true,w,hit,valid⟩
  have cost : socketCost cap ≤ slice := by unfold socketCost; split <;> omega
  have paid : v.ctrl.ticks+socketCost cap ≤ (Listener.Configured.time level minimum slice v).steps :=
    Nat.le_trans (Nat.add_le_add_left cost _) (Nat.le_max_right _ _)
  obtain ⟨w,hit,_,_,done⟩ := inLoop.positive loop src ops (Int.not_lt.mp failed) paid
  exact ⟨false,w,hit,done⟩

theorem uncappedRead (h : Context p req r x q addr 0) (ok : ready p = true)
    (listener : 0 ≤ descriptor x addr) (filled : Filled p r x y)
    (mk : make p req.budget (node req r x q addr y) = some j)
    (loop : Raw.Retry.listener (code r x q) = some l) (src : Script p r.parent l mark)
    (ops : Tail r.parent l hi lo) (wide : 19 ≤ slice) :
    let a := parentAt (node req r x q addr y) j (code r x q)
    let fd := descriptor x addr
    Valid p r.parent (code r x q) l fd 0 level minimum slice a := by
  intro a fd
  by_cases failed : answer a fd < 0
  · obtain ⟨w,hit,_,valid⟩ := uncappedError (level := level) (minimum := minimum)
      (slice := slice) h ok listener filled mk loop src (by omega) failed
    exact ⟨true,w,hit,valid⟩
  obtain ⟨w,hit,_,done⟩ := uncappedSocket (level := level) (minimum := minimum)
    h ok listener filled mk loop src ops wide (Int.not_lt.mp failed)
  exact ⟨false,w,hit,done⟩

theorem readable (root : Valid p f body l fd cap level minimum slice a)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark) (ops : Tail f l hi lo)
    (wide : 14 ≤ slice) (chain : Response.Retry p level minimum slice t a n s₀ v) :
    Valid p f body l fd cap level minimum slice v := by
  induction chain with
  | first => exact root
  | more prior hit ih =>
    obtain ⟨flag,w,h,next⟩ := ih
    rw [hit] at h
    cases h
    simp only [if_true] at next
    exact next.read loop src ops wide

#print axioms InLoop.read
#print axioms uncappedRead
#print axioms readable
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
