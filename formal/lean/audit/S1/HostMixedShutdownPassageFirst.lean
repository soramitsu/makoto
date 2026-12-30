import HostMixedShutdownPassageHeader

/-! Handle the initial true loop header and every failed read
    before the first socket. The first accepted socket initializes
    the recurrent count and both kinds of return use the same proof. -/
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

theorem Source.firstHeader (src : Source p f body l worker slice)
    (here : InLoop p f body l fd cap v) (late : 38 ≤ v.ctrl.ticks) :
    Again.atPC v = 32 ∧ Response.Waiting p level v := by
  have site : l.site = 32 := by
    have loop := src.loop
    unfold Raw.Retry.listener at loop
    split at loop <;> cases loop
    rfl
  obtain ⟨a,s,n,first,base,live,rfl⟩ := here
  have pc : Again.atPC (enterAt a body l first n s) = 32 := by
    simp [Again.atPC,enterAt,Mutex.movedTo,loopAt,state,Raw.Full.place,site]
  exact ⟨pc,rfl,rfl,Response.away (fun eq => (by decide : 32 ≠ 25) (pc.symm.trans eq)),late⟩

theorem openFork {status : Int} (hit : Arrived p f body l fd cap w status)
    (read : Script p f l mark) (ops : Tail f l hi lo) :
    WaitingFork p f body l fd cap 1 w status := by
  have h := hit.snapshot read ops
  have base : Frame p f (fixedAt w) := by
    have eq : fixedAt w = w := by unfold fixedAt carry; rw [← h.frame.held]
    rw [eq]
    exact h.frame
  exact ⟨h.cursor,base,⟨h.live,h.parent,h.count⟩,.inl h.frame.held,h.socket,h.positive,h.signed⟩

theorem Source.first (src : Source p f body l worker slice)
    (here : InLoop p f body l fd cap v) (fresh : Blank (store v))
    (slots : LateSlots f v) (late : 38 ≤ v.ctrl.ticks)
    (ok : enough fd cap n 0 v.data.host.tape = true) :
    RouteBound p (PoolCounter.installed p service level minimum slice worker caller o) v (5*n+1) := by
  induction n generalizing v with
  | zero =>
    have met : 0 < cap ∧ cap ≤ 0 := of_decide_eq_true ok
    omega
  | succ n ih =>
    let base := Clock.renew p service minimum slice worker
    obtain ⟨mark,read⟩ := src.read
    obtain ⟨hi,lo,ops⟩ := src.operations
    obtain ⟨flag,w,hit,result⟩ := here.read (level := level) (minimum := minimum)
      src.loop read ops src.wide
    have blank := (here.stable fresh src.loop read ops src.wide _ _ _ hit).1
    have kept := (LateSlots.prepared here slots src.loop read ops src.wide _ _ _ hit).1
    obtain ⟨pc,ready⟩ := src.firstHeader (level := level) here late
    have step := ready.dispatch (m := OptionStep.returning p level minimum slice worker base)
      (worker := worker) (minimum := minimum) (slice := slice) (b := caller) (o := o)
    rw [hit] at step
    have trace := Listener.Configured.received hit
    have nextTime : 38 ≤ w.ctrl.ticks := Nat.le_trans late (Nat.le_of_lt trace.time.1)
    rw [enough,if_neg (by omega : ¬ (0 < cap ∧ cap ≤ 0))] at ok
    change (if answer v fd < 0 then _ else _) = true at ok
    rw [trace.tape] at ok
    rw [Nat.mul_succ]
    refine .localStep (by rw [pc];decide) step ?_
    cases flag with
    | true =>
      have failed := (Response.another (level := level) late hit).2
      rw [if_pos failed] at ok
      simp only [if_true] at result
      exact (ih result blank kept nextTime ok).extend (by omega)
    | false =>
      have good := (Response.socket late hit).2.2
      rw [if_neg (by omega : ¬ answer v fd < 0)] at ok
      simp only [Bool.false_eq_true,if_false] at result
      obtain ⟨grant,deny⟩ := Bool.and_eq_true_iff.mp ok
      exact src.launch (openFork result read ops) (result.spare read ops blank)
        kept nextTime grant deny (fun _ h t => src.route h t)

#print axioms Source.firstHeader
#print axioms openFork
#print axioms Source.first
end Passage
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
