import HostMixedShutdownLater
import HostMixedPollingLateControl
import HostMixedPollingHeaders

/-! Move both forms of listener entry through the first pair
    of replies and the next parent turn, using the same proof
    for the shallow and deep caller frames. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (time send)
open EchoParent (SetupSpans Spans)
variable {p : Schema.Program} {f : Schema.Func}
    {minimum slice level n : Nat} {worker b : Raw.Budget} {o : Heap.Oracle}
    {a u v w : Mutex.Start} {t s₀ : Mutex.Table} {z : SetupSpans} {base : Mutex.Machine}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop} {cap : Nat}
    {mark : Spans} {hi lo : Schema.Span}

namespace Polling
open EchoParent (onCode doneCode)
open EchoReceive (bitLive)
variable {s : Store} {total : Nat} {tail : Raw.Spine Raw.Window} {xs : List Nat}


variable {req service : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {y : Trial emptyObs} {j : Constructor.Request}

def subsequent (p : Schema.Program) (f : Func) (req service : HostBox.Request emptyObs)
    (level minimum slice : Nat) (worker : Raw.Budget) (base : Mutex.Machine)
    (v : Mutex.Start) (j : Constructor.Request) (body : Raw.Block) (fd : Int) (cap : Nat) : Prop :=
  let m := FirstPair.machineAt p level minimum slice worker base req.budget req.oracle
  let t := launch v j body
  let a := parentAt v j body
  Both.allows req service v.ctrl.ticks 1 0 = true →
    Both.allows req service v.ctrl.ticks 6 1 = true →
      match Raw.Retry.listener body with
      | none => False
      | some l =>
        let goal := Later p f body l fd cap level minimum slice worker m
        let u := headerAt a body l a.ctrl.ticks cap
        if cap = 0 then goal t a else goal (t.resume 1 10 u) u

theorem progress (source : Layout p f body z) (loop : Raw.Retry.listener body = some l)
    (src : Script p f l mark) (ops : Tail f l hi lo)
    (calls : supports p = true) (close : closing p = true) (finish : Shutdown.Source.check p = true)
    (space : 0 < worker.steps ∧ 1 < worker.depth) (add : base.wrap 3 = AtomicWords.add)
    (wide : 19 ≤ slice) (frame : Frame p f (parentAt v j body))
    (live : Local p f (store (parentAt v j body)) fd cap)
    (blank : Blank (store (parentAt v j body))) (slots : LateSlots f (parentAt v j body))
    (late : 28 ≤ v.ctrl.ticks) :
    remaining p f req service level minimum slice worker base v j body fd cap ↔
      subsequent p f req service level minimum slice worker base v j body fd cap := by
  let t := launch v j body
  let a := parentAt v j body
  have site : a.ctrl = OptionStep.frame body 17 a.ctrl.ticks := rfl
  have stable := (atControl (level := level) (minimum := minimum) frame live blank site
    source loop src ops wide).2
  have prepared := preparedControl (level := level) (minimum := minimum) frame live slots site
    source loop src ops wide
  have late' : 38 ≤ a.ctrl.ticks := by change 38 ≤ v.ctrl.ticks+10; omega
  have one : Only t a := alone _
  have enough : 14 ≤ slice := by omega
  unfold remaining subsequent
  rw [loop]
  refine forall_congr' fun _ => forall_congr' fun _ => ?_
  by_cases off : cap = 0
  · subst cap
    simp only [if_true] at prepared stable ⊢
    exact laterTurns source loop src ops calls close finish space enough stable prepared
      ⟨one,Nat.lt_succ_self 1,rfl⟩ late' add req.budget req.oracle
  simp only [if_neg off] at prepared stable ⊢
  exact laterTurns source loop src ops calls close finish space enough stable prepared
    ⟨one.resume _,Nat.lt_succ_self 1,rfl⟩ (by change 38 ≤ a.ctrl.ticks+cost cap+3; omega)
    add req.budget req.oracle

#print axioms progress
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
