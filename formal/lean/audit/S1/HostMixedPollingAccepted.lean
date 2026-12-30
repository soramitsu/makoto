import HostMixedPollingSocket

/-! Successful reads cost 13 ticks on uncapped loop entry,
    14 with a cap, or 19 when discovery also runs the setup. -/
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

def Arrived (p : Schema.Program) (f : Func) (body : Raw.Block) (l : Raw.Loop)
    (fd : Int) (cap : Nat) (w : Mutex.Start) (status : Int) :=
  ∃ a s n, Frame p f a ∧ Empty p f s fd cap ∧ status = answer a fd ∧
    0 < status ∧ w = socketAt a body l n s fd cap

def socketCost (cap : Nat) := if cap = 0 then 13 else 14

theorem InLoop.positive {v : Mutex.Start} (inLoop : InLoop p f body l fd cap v)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark) (ops : Tail f l hi lo)
    (good : 0 ≤ answer v fd) (paid : v.ctrl.ticks+socketCost cap ≤ b.steps) :
    ∃ w, Listener.Configured.receive p b v = some (false,w,answer v fd) ∧
      Listener.Configured.discover p b f 41 v = some (routeTo cap counterPath) ∧
      w.ctrl.ticks = v.ctrl.ticks+socketCost cap ∧ Arrived p f body l fd cap w (answer v fd) := by
  obtain ⟨a,s,n,first,base,live,rfl⟩ := inLoop
  have ticks : n+due cap+8 = n+socketCost cap := by
    unfold due socketCost
    split <;> omega
  obtain ⟨result,path,pos⟩ := socketResult base live loop src ops good
    (by rw [ticks];exact paid : n+due cap+8 ≤ b.steps) first
  exact ⟨_,result,path,ticks,_,_,_,base,live,rfl,pos,rfl⟩

theorem uncappedSocket (h : Context p req r x q addr 0) (ok : ready p = true)
    (listener : 0 ≤ descriptor x addr) (filled : Filled p r x y)
    (mk : make p req.budget (node req r x q addr y) = some j)
    (loop : Raw.Retry.listener (code r x q) = some l) (src : Script p r.parent l mark)
    (ops : Tail r.parent l hi lo) (wide : 19 ≤ slice) :
    let a := parentAt (node req r x q addr y) j (code r x q)
    let fd := descriptor x addr
    0 ≤ answer a fd →
      ∃ w, Response.attempt p level minimum slice a = some (false,w,answer a fd) ∧
        w.ctrl.ticks = a.ctrl.ticks+19 ∧ Arrived p r.parent (code r x q) l fd 0 w (answer a fd) := by
  intro a fd good
  obtain ⟨z,source⟩ := layout h (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨base,live,_⟩ := Capacity.start h source listener filled mk
  let v := headerAt a (code r x q) l a.ctrl.ticks 0
  have inLoop : InLoop p r.parent (code r x q) l fd 0 v :=
    ⟨a,_,_,true,base,Empty.initial live source,rfl⟩
  have paid : v.ctrl.ticks+socketCost 0 ≤ (Listener.Configured.time level minimum slice a).steps :=
    Nat.le_trans (Nat.add_le_add_left wide _) (Nat.le_max_right _ _)
  obtain ⟨w,result,path,time,done⟩ := inLoop.positive loop src ops good paid
  have short := Option.isSome_iff_exists.mpr ⟨_,path⟩
  exact ⟨w,uncapped h ok listener filled mk loop short result,time,done⟩

#print axioms InLoop.positive
#print axioms uncappedSocket
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
