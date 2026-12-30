import HostMixedShutdownPassageGrantWatch

/-! Transfer a short load through the actual cell-two action
    and the comparison turn, preserving the wake credit until
    the listener can park. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Passage.Frontier
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
open Interrupt.Restart (First Front Reached)
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

namespace ListenerSteps
open Listener.Positive (codes)
variable {b : Raw.Budget} {i tag now : Nat} {sp : Shutdown.Spans}
    {s t : Mutex.Table} {yes : Bool}

local notation "system" => PoolCounter.installed p service level minimum slice worker caller o

local notation "budget" => clock level minimum slice j
local notation "answered" => Signal.Tree.answered p worker budget m j 1
local notation "mainOK" => Signal.Tree.answered p worker budget system j 1

variable {act : Mutex.Act} {q : Mutex.Start} {x : Int}

theorem Credit.same (credit : Credit j) (same : u.main = j.main)
    (slots : u.pool.tasks = (j.pool.resume 1 10 w).tasks) : Credit u := by
  rcases credit.resumed (w := w) with ⟨i,lo,tag,worker,live⟩|note
  · exact .inl ⟨i,lo,tag,worker,by rw [slots];exact live⟩
  right
  rw [same]
  exact note

theorem Watching.select (watch : Watching p j) (balance : Counted p j)
    (wide : 4 ≤ slice) (valid : PoolCounter.Valid j.pool)
    (hit : Signal.turn p worker system j 1 yes = some u) : Watching p u := by
  let base := Clock.renew p service minimum slice worker
  let m := PoolCounter.installed p service level minimum slice worker caller o
  obtain ⟨f,body,sp,fd,cap,total,v,src,live,late,phase⟩ := watch
  obtain ⟨same,_,_,who,free,fire⟩ := Signal.ordinary installed hit
  cases Option.some.inj (live.symm.trans who)
  let b := time level minimum slice v
  have paid : v.ctrl.ticks+4 ≤ b.steps := by simp only [b,time,Listener.allowance]; omega
  cases phase with
  | poll ready =>
    obtain ⟨x,cell,range⟩ := valid.cell
    have fits : 0 ≤ x ∧ x < 2^64 := of_decide_eq_true range
    have room : v.ctrl.ticks < b.steps := by omega
    have request := ready.load src room
    have dispatch := ready.dispatch late request worker base caller o
    rw [show m.dispatch v = _ from dispatch] at fire
    have eq := ((Listener.Positive.loaded request).firing (m := m) rfl cell _).mp fire
    have pool := Tasks.State.running.inj eq
    obtain ⟨stored,tick,_⟩ := ready.resume src room fits
    refine ⟨_,_,_,_,_,_,_,src,?_,?_,.test stored ?_⟩
    · rw [pool]; exact (Listener.Positive.returned p b v j.pool x).1
    · rw [tick]; omega
    intro short
    have credit := balance _ _ _ _ _ _ _ live ready x cell short
    exact credit.same (w := Listener.Positive.save p b v 46 (EchoCounter.word x))
      same (by rw [pool];rfl)
  | @test x loaded short =>
    obtain ⟨w,hit,choice,tick,_⟩ := loaded.compare src (by omega : v.ctrl.ticks+2 ≤ b.steps)
    have next : m.dispatch v = .next w := loaded.dispatch late hit worker base caller o
    rw [next] at fire
    obtain ⟨pool,state⟩ := u
    cases fire
    by_cases enough : x ≥ (total : Int)
    · rw [decide_eq_true enough] at choice
      exact ⟨_,_,_,_,_,_,w,src,rfl,by omega,.exit choice⟩
    rw [decide_eq_false enough] at choice
    exact ⟨_,_,_,_,_,_,w,src,rfl,by omega,
      .park choice ((short (by omega)).same (w := w) same rfl)⟩
  | park choice _ =>
    exact False.elim ((free rfl).2 (by rw [choice.ctrl];rfl))
  | exit choice =>
    have finish := choice.finish src paid
    have ret : m.dispatch v = .ret (number 0 .U8) :=
      choice.dispatch late finish worker base caller o
    rw [ret] at fire
    have eq := (Listener.Positive.terminal finish m j.pool _).mp fire
    contradiction

#print axioms Credit.same
#print axioms Watching.select
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
