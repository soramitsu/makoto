import HostMixedPollingSpare

/-! The ordinary prefix writes at most slot 30. Save the exact
    close and increment receipts through either read outcome. -/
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

open Listener.Configured Listener.Configured.Reply
variable {d : Again.Increment} {lim cost budget : Raw.Budget} {prior : Int}

theorem highResult (s : Store) (cap : Nat) (x : Int) (i : Nat) (lo : 31 ≤ i) :
    (signed (checked s cap) x).locals[i]? = s.locals[i]? := by
  unfold signed copied returned checked selected tested
  split <;> simp [EchoReceive.put,show 28 ≠ i by omega,show 27 ≠ i by omega,
    show 26 ≠ i by omega,show 25 ≠ i by omega,show 24 ≠ i by omega,show 23 ≠ i by omega]

theorem highUpdate (s : Store) (total : Nat) (i : Nat) (lo : 31 ≤ i) :
    (Count.counted s total).locals[i]? = s.locals[i]? := by
  simp [Count.counted,Count.bumped,Count.room,EchoReceive.put,show 30 ≠ i by omega,
    show 29 ≠ i by omega,show 22 ≠ i by omega]

theorem Next.retains (h : Next p f body l fd cap total v)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark) (ops : Tail f l hi lo)
    (openCap : cap = 0 ∨ total < cap) (free : Spare v) (wide : 14 ≤ slice)
    (read : Response.attempt p level minimum slice v = some (flag,w,status)) :
    Spare w := by
  let b := time level minimum slice v
  have paid : v.ctrl.ticks+14 ≤ b.steps :=
    Nat.le_trans (Nat.add_le_add_left wide _) (Nat.le_max_right _ _)
  have late : v.ctrl.ticks+due cap+8 ≤ b.steps := by
    unfold due
    split <;> omega
  by_cases failed : answer v fd < 0
  · obtain ⟨hit,_,_,_⟩ := Count.errorResult (a := fixedAt v) h.base h.live loop src
      failed openCap (by omega : v.ctrl.ticks+due cap+5 ≤ b.steps) false
    rw [h.enter] at hit
    cases Option.some.inj (read.symm.trans (carryRead hit v.aux))
    refine free.retain (highResult (store v) cap (answer v fd)) ?_ rfl
    change (signed (checked (store v) cap) (answer v fd)).tickets = (store v).tickets
    unfold signed copied returned checked selected tested
    split <;> simp [EchoReceive.put,h.live.tickets]
  obtain ⟨hit,_,_⟩ := Count.socketResult (a := fixedAt v) h.base h.live loop src ops
    openCap (Int.not_lt.mp failed) late false
  rw [h.enter] at hit
  cases Option.some.inj (read.symm.trans (carryRead hit v.aux))
  refine free.retain ?_ ?_ rfl
  · intro i lo
    exact (highUpdate _ total i lo).trans (highResult (store v) cap (answer v fd) i lo)
  change (Count.counted (signed (checked (store v) cap) (answer v fd)) total).tickets =
    (store v).tickets
  unfold Count.counted Count.bumped Count.room signed copied returned checked selected tested
  split <;> simp [EchoReceive.put,h.live.tickets]

#print axioms highResult
#print axioms highUpdate
#print axioms Next.retains
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
