import HostMixedPollingError

/-! Repeat the read proof from any admitted loop header,
    including the first. The next status is taken directly
    from the current tape, without a supplied path or result. -/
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

def InLoop (p : Schema.Program) (f : Func) (body : Raw.Block) (l : Raw.Loop)
    (fd : Int) (cap : Nat) (v : Mutex.Start) : Prop :=
  ∃ a s n first, Frame p f a ∧ Empty p f s fd cap ∧ v = enterAt a body l first n s

def errorCost (cap : Nat) := if cap = 0 then 10 else 11

theorem InLoop.negative {v : Mutex.Start} (inLoop : InLoop p f body l fd cap v)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark)
    (failure : answer v fd < 0) (paid : v.ctrl.ticks+errorCost cap ≤ b.steps) :
    ∃ w, Listener.Configured.receive p b v = some (true,w,answer v fd) ∧
      Listener.Configured.discover p b f 41 v = some (routeTo cap [44]) ∧
      w.ctrl.ticks = v.ctrl.ticks+errorCost cap ∧ InLoop p f body l fd cap w := by
  obtain ⟨a,s,n,first,base,live,rfl⟩ := inLoop
  have ticks : n+due cap+5 = n+errorCost cap := by
    unfold due errorCost
    split <;> omega
  obtain ⟨result,path,base',next⟩ := errorResult base live loop src failure
    (by rw [ticks];exact paid : n+due cap+5 ≤ b.steps) first
  exact ⟨_,result,path,ticks,_,_,_,_,base',next,rfl⟩

theorem InLoop.step {v : Mutex.Start} (inLoop : InLoop p f body l fd cap v)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark)
    (failure : answer v fd < 0) (wide : 11 ≤ slice) :
    ∃ w, Response.attempt p level minimum slice v = some (true,w,answer v fd) ∧
      w.ctrl.ticks = v.ctrl.ticks+errorCost cap ∧ InLoop p f body l fd cap w := by
  have cost : errorCost cap ≤ slice := by unfold errorCost; split <;> omega
  have paid : v.ctrl.ticks+errorCost cap ≤ (Listener.Configured.time level minimum slice v).steps :=
    Nat.le_trans (Nat.add_le_add_left cost _) (Nat.le_max_right _ _)
  obtain ⟨w,result,_,time,next⟩ := inLoop.negative loop src failure paid
  exact ⟨w,result,time,next⟩

theorem uncappedError (h : Context p req r x q addr 0) (ok : ready p = true)
    (listener : 0 ≤ descriptor x addr) (filled : Filled p r x y)
    (mk : make p req.budget (node req r x q addr y) = some j)
    (loop : Raw.Retry.listener (code r x q) = some l) (src : Script p r.parent l mark)
    (wide : 16 ≤ slice) :
    let a := parentAt (node req r x q addr y) j (code r x q)
    let fd := descriptor x addr
    answer a fd < 0 →
      ∃ w, Response.attempt p level minimum slice a = some (true,w,answer a fd) ∧
        w.ctrl.ticks = a.ctrl.ticks+16 ∧ InLoop p r.parent (code r x q) l fd 0 w := by
  intro a fd failure
  obtain ⟨z,source⟩ := layout h (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨base,live,_⟩ := Capacity.start h source listener filled mk
  let v := headerAt a (code r x q) l a.ctrl.ticks 0
  have inLoop : InLoop p r.parent (code r x q) l fd 0 v :=
    ⟨a,_,_,true,base,Empty.initial live source,rfl⟩
  have paid : v.ctrl.ticks+errorCost 0 ≤ (Listener.Configured.time level minimum slice a).steps :=
    Nat.le_trans (Nat.add_le_add_left wide _) (Nat.le_max_right _ _)
  obtain ⟨w,result,path,time,next⟩ := inLoop.negative loop src failure paid
  have short := Option.isSome_iff_exists.mpr ⟨_,path⟩
  exact ⟨w,uncapped h ok listener filled mk loop short result,time,next⟩

#print axioms InLoop.negative
#print axioms InLoop.step
#print axioms uncappedError
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
