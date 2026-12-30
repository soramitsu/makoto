import HostMixedShutdownDrainAwake

/-! A suspended parent spends the ready turn. An immediate retry
    spends the permit. A worker can raise the balance by at most
    four, even when it wakes a sleeping listener. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Drain
open Listener.Positive (codes)
variable {f : Func} {body : Raw.Block} {z : Shutdown.Spans} {fd : Int} {cap total i n : Nat}
    {j u : Signal.Joint} {now : Nat} {k : Signal.Choice} {yes : Bool} {w : Mutex.Start}
    {xs : List Nat} {ks : List Turn}

theorem sleep (h : Watch p f body z fd cap total j i) (src : Layout p f body z)
    (wide : 4 ≤ slice) (hit : Signal.sleep p (clock level minimum slice j) j now = some u) :
    Lower p f body z fd cap total j i u := by
  obtain ⟨running,v,live,late,phase⟩ := h
  let b := time level minimum slice v
  have paid : v.ctrl.ticks+3 ≤ b.steps := by simp only [b,time,Listener.allowance]; omega
  simp only [Signal.sleep,clock,live] at hit
  obtain ⟨⟨status,op⟩,slept,result⟩ := Option.bind_eq_some_iff.mp hit
  simp only [Listener.Positive.sleep,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,decide_eq_true_eq] at slept
  obtain ⟨_,⟨⟨⟨_,ready⟩,_⟩,_⟩,_,switched,reply⟩ := slept
  cases permit : j.main.permit with
  | false =>
    simp [Cooperative.park,running,permit] at reply
    obtain ⟨rfl,rfl⟩ := reply
    cases result
    refine ⟨i,⟨rfl,v,live,late,phase⟩,rfl,?_⟩
    simp [credit,ready,permit]
  | true =>
    simp [Cooperative.park,running,permit,Option.bind_eq_some_iff] at reply
    obtain ⟨w,ok,rfl,rfl⟩ := reply
    cases result
    obtain ⟨rfl,again,tick⟩ := phase.retry src paid ok
    refine ⟨3,⟨rfl,w,rfl,by omega,again⟩,rfl,?_⟩
    simp [credit,permit]
    omega

theorem unpark (s : Listener.Positive.Meta) :
    (Cooperative.unpark codes s).cancelled = s.cancelled ∧
    credit (Cooperative.unpark codes s) ≤ credit s + 4 := by
  unfold Cooperative.unpark
  split
  · exact ⟨rfl,Nat.le_add_right _ _⟩
  split
  · refine ⟨rfl,?_⟩
    cases permit : s.permit <;> simp [credit,Cooperative.Meta.woken,permit] <;> omega
  refine ⟨rfl,?_⟩
  simp only [credit,if_true]
  omega

#print axioms sleep
#print axioms unpark
end Drain
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
