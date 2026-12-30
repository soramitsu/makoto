import HostMixedShutdownJointDelivery
import HostMixedShutdownJointSufficient
import HostMixedShutdownJointDepth

/-! Track the actual listener through the load, comparison, park
    and final return. Each ordinary listener turn strictly lowers its
    phase even if a worker increment wraps the counter. -/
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

inductive Phase (p : Schema.Program) (f : Func) (body : Raw.Block) (z : Shutdown.Spans)
    (fd : Int) (cap total : Nat) (v : Mutex.Start) : Nat → Prop where
  | poll (h : Ready p f body z v fd cap total) : Phase p f body z fd cap total v 3
  | test {x : Int} (h : Loaded p f body z v fd cap total x) : Phase p f body z fd cap total v 2
  | park (h : Choice p f body z v fd cap total false) : Phase p f body z fd cap total v 1
  | exit (h : Choice p f body z v fd cap total true) : Phase p f body z fd cap total v 0

def Watch (p : Schema.Program) (f : Func) (body : Raw.Block) (z : Shutdown.Spans)
    (fd : Int) (cap total : Nat) (j : Signal.Joint) (i : Nat) :=
  j.main.cancelled = false ∧ ∃ v, j.pool.tasks.read 1 = some (.live 10 v) ∧
    38 ≤ v.ctrl.ticks ∧ Phase p f body z fd cap total v i

def credit (s : Listener.Positive.Meta) :=
  (if s.permit then 3 else 0) + (if s.wake.isSome then 3 else 0) +
    (if s.wait = .ready then 1 else 0)

def Lower (p : Schema.Program) (f : Func) (body : Raw.Block) (z : Shutdown.Spans)
    (fd : Int) (cap total : Nat) (j : Signal.Joint) (i : Nat) (u : Signal.Joint) :=
  ∃ a, Watch p f body z fd cap total u a ∧ u.pool.tasks.next = j.pool.tasks.next ∧
    a + credit u.main < i + credit j.main

theorem select (h : Watch p f body z fd cap total j i) (src : Layout p f body z)
    (wide : 4 ≤ slice) (valid : PoolCounter.Valid j.pool)
    (hit : Signal.turn p worker
      (PoolCounter.installed p service level minimum slice worker caller o) j 1 yes = some u) :
    Lower p f body z fd cap total j i u := by
  let base := Clock.renew p service minimum slice worker
  let m := PoolCounter.installed p service level minimum slice worker caller o
  obtain ⟨running,v,live,late,phase⟩ := h
  obtain ⟨same,_,_,who,free,fire⟩ := Signal.ordinary installed hit
  cases Option.some.inj (live.symm.trans who)
  let b := time level minimum slice v
  have paid : v.ctrl.ticks+4 ≤ b.steps := by simp only [b,time,Listener.allowance]; omega
  have kept : u.main.cancelled = false := same.symm ▸ running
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
    refine ⟨2,⟨kept,_,?_,?_,.test stored⟩,?_,by rw [same];omega⟩
    · rw [pool]; exact (Listener.Positive.returned p b v j.pool x).1
    · rw [tick]; omega
    rw [pool]; rfl
  | @test x loaded =>
    obtain ⟨w,hit,choice,tick,_⟩ := loaded.compare src (by omega : v.ctrl.ticks+2 ≤ b.steps)
    have next : m.dispatch v = .next w := loaded.dispatch late hit worker base caller o
    rw [next] at fire
    obtain ⟨pool,state⟩ := u
    cases fire
    generalize decide (x ≥ (total : Int)) = done at choice
    cases done
    · exact ⟨1,⟨kept,w,rfl,by omega,.park choice⟩,rfl,by rw [same];omega⟩
    exact ⟨0,⟨kept,w,rfl,by omega,.exit choice⟩,rfl,by rw [same];omega⟩
  | park choice =>
    exact False.elim ((free rfl).2 (by rw [choice.ctrl];rfl))
  | exit choice =>
    have finish := choice.finish src paid
    have ret : m.dispatch v = .ret (number 0 .U8) :=
      choice.dispatch late finish worker base caller o
    rw [ret] at fire
    have eq := (Listener.Positive.terminal finish m j.pool _).mp fire
    contradiction

#print axioms select
end Drain
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
