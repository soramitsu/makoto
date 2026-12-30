import HostMixedPollingForever

/-! Discharge the installed two-grant schedule whenever every
    accept fails, at arbitrary capacity and original arrival time.
    All other tapes retain the full configured scheduler duty. -/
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

variable {service : HostBox.Request emptyObs}

theorem allErrors (h : Context p req r x q addr cap) (ok : ready p = true)
    (checks : check p = true) (listener : 0 ≤ descriptor x addr) (filled : Filled p r x y)
    (mk : make p req.budget (node req r x q addr y) = some j)
    (wide : 16 ≤ slice) :
    let v := node req r x q addr y
    let a := parentAt v j (code r x q)
    Refused a (descriptor x addr) →
      Response.required p req service level minimum slice worker m v j (code r x q) cap := by
  intro v a failed
  obtain ⟨z,l,source,loop⟩ := inspected h ok
  obtain ⟨mark,src⟩ := script source loop checks
  have enough : 11 ≤ slice := by omega
  unfold Response.required
  intro _ _ _ _ _
  split
  next off =>
    subst cap
    obtain ⟨w,hit,_,valid⟩ := uncappedError (level := level) (minimum := minimum)
      h ok listener filled mk loop src wide (failed 0)
    exact closed (cap := 0) ⟨w,hit,valid⟩ loop src enough failed
  next on =>
    rw [loop]
    obtain ⟨base,live,_⟩ := Capacity.start h source listener filled mk
    let u := headerAt a (code r x q) l a.ctrl.ticks cap
    have here : InLoop p r.parent (code r x q) l (descriptor x addr) cap u :=
      ⟨a,_,_,true,base,Empty.initial live source,rfl⟩
    exact closed (here.more loop src enough failed) loop src enough failed

theorem safe (h : Context p req r x q addr cap) (ok : ready p = true)
    (checks : check p = true) (lower : Minimum.checked p = true)
    (listener : 0 ≤ descriptor x addr) (filled : Filled p r x y)
    (mk : make p req.budget (node req r x q addr y) = some j) (wide : 16 ≤ slice) :
    let v := node req r x q addr y
    let a := parentAt v j (code r x q)
    let d := Response.control p level minimum slice worker req.budget req.oracle m
    Refused a (descriptor x addr) →
      Offset.Alone.Safe d (.running (launch v j (code r x q))) := by
  intro v a d failed
  obtain ⟨z,l,source,loop⟩ := inspected h ok
  obtain ⟨mark,src⟩ := script source loop checks
  obtain ⟨_,lp,_,_,seen⟩ := Capacity.enterAt h ok listener filled mk level
  rw [loop] at lp
  cases lp
  have late : 38 ≤ a.ctrl.ticks := by
    change 38 ≤ (position r x q y).ticks+10
    have cost := Minimum.bound h lower filled
    omega
  have enough : 11 ≤ slice := by omega
  have one : Only (launch v j (code r x q)) a := alone _
  apply (seen.turn one).mpr
  unfold remaining
  split
  next on =>
    refine ⟨Nat.le_trans (Nat.add_le_add_left (by omega : 7 ≤ slice) _) (Nat.le_max_right _ _),?_⟩
    let u := headerAt a (code r x q) l a.ctrl.ticks cap
    have begun : 38 ≤ u.ctrl.ticks := by
      change 38 ≤ a.ctrl.ticks+cost cap+3
      omega
    obtain ⟨base,live,_⟩ := Capacity.start h source listener filled mk
    have here : InLoop p r.parent (code r x q) l (descriptor x addr) cap u :=
      ⟨a,_,_,true,base,Empty.initial live source,rfl⟩
    exact (Response.readyRead seen.header seen.next begun (one.resume _)).mpr
      (closed (here.more loop src enough failed) loop src enough failed)
  next off =>
    have offCap : cap = 0 := by
      apply Classical.byContradiction
      intro nonzero
      exact off ⟨late,nonzero⟩
    have miss := seen.first.trans (if_neg off)
    subst cap
    obtain ⟨w,hit,_,valid⟩ := uncappedError (level := level) (minimum := minimum)
      h ok listener filled mk loop src wide (failed 0)
    exact (Response.readyRead seen.test miss late one).mpr
      (closed (cap := 0) ⟨w,hit,valid⟩ loop src enough failed)

#print axioms allErrors
#print axioms safe
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
