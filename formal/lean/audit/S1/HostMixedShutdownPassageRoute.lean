import HostMixedShutdownPassageLaunch

/-! Each read spends a single listener turn. Failed reads preserve
    the count. A successful read leaves four additional turns for
    the longer fork outcome. Closing the listener takes one turn. -/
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

namespace Passage
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

theorem Source.finishNow (src : Source p f body l worker slice)
    (parent : Polling.Ready p f body l fd cap total v) (met : 0 < cap ∧ cap ≤ total)
    (n : Nat) :
    RouteBound p (PoolCounter.installed p service level minimum slice worker caller o) v (n+1) := by
  obtain ⟨z,layout⟩ := src.shape
  obtain ⟨mark,read⟩ := src.read
  obtain ⟨hi,lo,ops⟩ := src.operations
  obtain ⟨wait,exit,source,copy⟩ := Shutdown.Source.verified src.finish layout.fn layout.program
  have wide := src.wide
  obtain ⟨w,step,ready,_,elapsed⟩ := parent.dispatchStop layout src.loop read ops exit source
    copy met (by omega : 11 ≤ slice) level minimum worker
    (Clock.renew p service minimum slice worker) caller o
  have late := parent.late
  exact .localStep (by rw [src.header parent];decide) step (.done exit ready (by omega))

theorem Source.route (src : Source p f body l worker slice)
    (parent : Polling.Ready p f body l fd cap total v)
    (ok : enough fd cap n total v.data.host.tape = true) :
    RouteBound p (PoolCounter.installed p service level minimum slice worker caller o) v (5*n+1) := by
  induction n generalizing total v with
  | zero =>
    exact src.finishNow parent (of_decide_eq_true ok) 0
  | succ n ih =>
    by_cases met : 0 < cap ∧ cap ≤ total
    · exact src.finishNow parent met _
    have openCap : cap = 0 ∨ total < cap := by omega
    let base := Clock.renew p service minimum slice worker
    obtain ⟨mark,read⟩ := src.read
    obtain ⟨hi,lo,ops⟩ := src.operations
    obtain ⟨flag,w,hit,held,result⟩ :=
      parent.next.poll (level := level) (minimum := minimum) src.loop read ops openCap src.wide
    have spare := parent.next.retains src.loop read ops openCap parent.free src.wide hit
    have fresh := parent.next.lateSlots src.loop read ops openCap parent.slots src.wide hit
    have ready := parent.next.waiting (level := level) src.loop parent.late
    have step := ready.dispatch (m := OptionStep.returning p level minimum slice worker base)
      (worker := worker) (minimum := minimum) (slice := slice) (b := caller) (o := o)
    rw [hit] at step
    have trace := Listener.Configured.received hit
    have late : 38 ≤ w.ctrl.ticks := Nat.le_trans parent.late (Nat.le_of_lt trace.time.1)
    rw [enough,if_neg met] at ok
    change (if answer v fd < 0 then _ else _) = true at ok
    rw [trace.tape] at ok
    rw [Nat.mul_succ]
    refine .localStep (by rw [src.header parent];decide) step ?_
    cases flag with
    | true =>
      have failed := (Response.another (level := level) parent.late hit).2
      rw [if_pos failed] at ok
      simp only [if_true] at result
      exact (ih ⟨⟨result.2,spare,late⟩,fresh⟩ ok).extend (by omega)
    | false =>
      have good := (Response.socket parent.late hit).2.2
      rw [if_neg (by omega : ¬ answer v fd < 0)] at ok
      simp only [Bool.false_eq_true,if_false] at result
      obtain ⟨grant,deny⟩ := Bool.and_eq_true_iff.mp ok
      exact src.launch result.2 spare fresh late grant deny (fun _ h t => ih h t)

#print axioms Source.finishNow
#print axioms Source.route
end Passage
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
