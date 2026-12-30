import HostMixedPollingBlank

/-! Carry blank destinations through arbitrary retries, even
    when the first read performs the six-tick uncapped setup. -/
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

def Stable (p : Schema.Program) (f : Func) (body : Raw.Block) (l : Raw.Loop)
    (fd : Int) (cap level minimum slice : Nat) (v : Mutex.Start) :=
  ∀ flag w x, Response.attempt p level minimum slice v = some (flag,w,x) →
    Blank (store w) ∧ (flag = true → InLoop p f body l fd cap w)

theorem InLoop.preserved (here : InLoop p f body l fd cap v) (fresh : Blank (store v))
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark) (ops : Tail f l hi lo)
    (paid : v.ctrl.ticks+socketCost cap ≤ b.steps) :
    ∃ flag w x, Listener.Configured.receive p b v = some (flag,w,x) ∧
      (Listener.Configured.discover p b f 41 v).isSome = true ∧
      Blank (store w) ∧ (flag = true → InLoop p f body l fd cap w) := by
  obtain ⟨a,s,n,first,base,live,rfl⟩ := here
  change Blank s at fresh
  change n+socketCost cap ≤ b.steps at paid
  have bound : n+due cap+8 ≤ b.steps := by
    unfold due
    unfold socketCost at paid
    split <;> split at paid <;> omega
  by_cases fail : answer a fd < 0
  · obtain ⟨hit,path,caller,next⟩ :=
      errorResult base live loop src fail (by omega : n+due cap+5 ≤ b.steps) first
    exact ⟨_,_,_,hit,Option.isSome_iff_exists.mpr ⟨_,path⟩,
      fresh.result cap (answer a fd),fun _ => ⟨_,_,_,_,caller,next,rfl⟩⟩
  obtain ⟨hit,path,_⟩ := socketResult base live loop src ops (Int.not_lt.mp fail) bound first
  exact ⟨_,_,_,hit,Option.isSome_iff_exists.mpr ⟨_,path⟩,
    (fresh.result cap (answer a fd)).update,by intro h; contradiction⟩

theorem InLoop.stable (here : InLoop p f body l fd cap v) (fresh : Blank (store v))
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark) (ops : Tail f l hi lo)
    (wide : 14 ≤ slice) : Stable p f body l fd cap level minimum slice v := by
  have cost : socketCost cap ≤ slice := by unfold socketCost; split <;> omega
  have paid : v.ctrl.ticks+socketCost cap ≤ (time level minimum slice v).steps :=
    Nat.le_trans (Nat.add_le_add_left cost _) (Nat.le_max_right _ _)
  obtain ⟨_,_,_,hit,_,after⟩ := here.preserved fresh loop src ops paid
  intro flag w x read
  cases Option.some.inj (read.symm.trans hit)
  exact after

theorem stableAlong {s₀ : Mutex.Table} (root : Stable p f body l fd cap level minimum slice a)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark)
    (ops : Tail f l hi lo) (wide : 14 ≤ slice)
    (chain : Response.Retry p level minimum slice t a n s₀ v) :
    Stable p f body l fd cap level minimum slice v := by
  induction chain with
  | first => exact root
  | more _ hit ih =>
    obtain ⟨fresh,valid⟩ := ih _ _ _ hit
    exact (valid rfl).stable fresh loop src ops wide

#print axioms InLoop.preserved
#print axioms InLoop.stable
#print axioms stableAlong
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
