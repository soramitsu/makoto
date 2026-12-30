import HostMixedShutdownDrainPhase

/-! A checked park identifies site 72. A successful return from
    that site resumes the same listener at site 68, and uses up
    one notification or an already available permit. -/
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

open Listener.Positive (park awake)

theorem Phase.waiting {b : Raw.Budget} {ctrl : Listener.Positive.Ctrl}
    (phase : Phase p f body z fd cap total v i) (ok : Listener.Positive.park p b v = some ctrl) :
    i = 1 ∧ Choice p f body z v fd cap total false := by
  obtain ⟨_,selected⟩ := (Listener.Positive.switched ok).choice
  obtain ⟨window,tail,loc,next,stack,read⟩ := selected.site
  have pc : Raw.Full.place Raw.machine v.ctrl.live.stack = 72 := by
    simp [stack,Raw.Full.place,read,Listener.Positive.target]
  cases phase with
  | park choice => exact ⟨rfl,choice⟩
  | poll h => rw [h.ctrl] at pc; exact False.elim ((by decide : 68 ≠ 72) pc)
  | test h => rw [h.ctrl] at pc; exact False.elim ((by decide : 69 ≠ 72) pc)
  | exit h => rw [h.ctrl] at pc; exact False.elim ((by decide : 71 ≠ 72) pc)

theorem Phase.retry {b : Raw.Budget} {value : Raw.Full.Value}
    (phase : Phase p f body z fd cap total v i) (src : Layout p f body z)
    (paid : v.ctrl.ticks+3 ≤ b.steps) (hit : awake p b v value = some w) :
    i = 1 ∧ Phase p f body z fd cap total w 3 ∧ w.ctrl.ticks = v.ctrl.ticks+3 := by
  have code := (Listener.Positive.retried hit).code
  have parkOk : ∃ c, Listener.Positive.park p b v = some c := by
    rw [awake] at hit
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨c,ran,_⟩ := Option.bind_eq_some_iff.mp rest
    exact ⟨c,ran⟩
  obtain ⟨_,ok⟩ := parkOk
  obtain ⟨rfl,choice⟩ := phase.waiting ok
  have enabled := choice.pending src paid
  have result : Retake p b f body z v w fd cap total value := by
    obtain ⟨u,again⟩ : ∃ u, Retake p b f body z v u fd cap total value := by
      rcases code with rfl|rfl
      · exact enabled.retry
      exact enabled.cancel
    cases Option.some.inj (again.awake.symm.trans hit)
    exact again
  exact ⟨rfl,.poll result.ready,result.elapsed⟩

theorem wake (h : Watch p f body z fd cap total j i) (src : Layout p f body z)
    (wide : 4 ≤ slice) (hit : Signal.resume p (clock level minimum slice j) j = some u) :
    Lower p f body z fd cap total j i u := by
  obtain ⟨running,v,live,late,phase⟩ := h
  let b := time level minimum slice v
  have paid : v.ctrl.ticks+3 ≤ b.steps := by simp only [b,time,Listener.allowance]; omega
  simp only [Signal.resume,clock,live,Listener.Positive.wake,Option.bind_eq_bind,
    Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
  obtain ⟨_,_,⟨_,_,_,sent,w,ok,rfl,rfl⟩,rfl⟩ := hit
  obtain ⟨rfl,again,tick⟩ := phase.retry src paid ok
  refine ⟨3,⟨running,w,rfl,by omega,again⟩,rfl,?_⟩
  simp only [credit,sent,Option.isSome_some,Option.isSome_none,if_true,Bool.false_eq_true,if_false]
  omega

#print axioms Phase.waiting
#print axioms Phase.retry
#print axioms wake
end Drain
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
