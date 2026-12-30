import HostMixedShutdownPassageFrontierSource

/-! Reachable metadata on the rolling clock. Waiting and queued
    wakes can occur only while the same listener occupies site 72.
    A blocked listener never holds an unused wake permit. -/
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

def Mode (j : Signal.Joint) : Prop :=
  j.main.id = 1 ∧ j.main.result = none ∧
    (Cooperative.Active j.main ∨ ∃ v, j.pool.tasks.read 1 = some (.live 10 v) ∧
      Again.atPC v = 72 ∧
      ((j.main.wait = .park none ∧ j.main.wake = none ∧ j.main.permit = false) ∨
       (j.main.wait = .ready ∧ j.main.wake = some codes.ok)))

theorem Mode.active (h : Mode j) (live : j.pool.tasks.read 1 = some (.live 10 v))
    (away : Again.atPC v ≠ 72) : Cooperative.Active j.main := by
  rcases h.2.2 with ok|⟨_,slot,pc,_⟩
  · exact ok
  cases Option.some.inj (slot.symm.trans live)
  exact (away pc).elim

theorem Mode.signal (h : Mode j) (notice : Signal.Signalled p worker m j i u) :
    Mode u := by
  obtain ⟨id,none,act|⟨v,slot,pc,wait⟩⟩ := h
  · simp only [Mode,notice.wake,Cooperative.unpark,none,Option.isSome_none,
      Bool.false_eq_true,if_false,act.1]
    exact ⟨id,True.intro,.inl ⟨rfl,act.2.1,rfl⟩⟩
  have same : u.pool.tasks.read 1 = some (.live 10 v) := by
    rw [notice.after]
    simp [Signal.done,Tasks.Table.put,Ne.symm notice.worker,slot]
  rcases wait with ⟨off,_⟩|⟨on,sent⟩
  · simp only [Mode,notice.wake,Cooperative.unpark,none,Option.isSome_none,
      Bool.false_eq_true,if_false,off]
    exact ⟨id,none,.inr ⟨_,same,pc,.inr ⟨rfl,rfl⟩⟩⟩
  simp only [Mode,notice.wake,Cooperative.unpark,none,Option.isSome_none,
    Bool.false_eq_true,if_false,on]
  exact ⟨id,True.intro,.inr ⟨_,same,pc,.inr ⟨True.intro,sent⟩⟩⟩

theorem Mode.sleep (h : Mode j) (run : Signal.sleep p b j now = some u) : Mode u := by
  have active : Cooperative.Active j.main := by
    unfold Signal.sleep at run
    split at run <;> try contradiction
    obtain ⟨⟨_,_⟩,slept,_⟩ := Option.bind_eq_some_iff.mp run
    simp only [Listener.Positive.sleep,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none] at slept
    exact ⟨slept.choose_spec.1.1.1.2,slept.choose_spec.1.1.2,h.2.1⟩
  cases Signal.slept run with
  | blocked live atPark ok off =>
    exact ⟨h.1,h.2.1,.inr ⟨_,live,(Interrupt.fromSleep live run).2,
      .inl ⟨rfl,active.2.1,off⟩⟩⟩
  | cancelled | early => exact ⟨h.1,h.2.1,.inl active⟩

theorem Mode.kept (h : Mode j) (low : 1 < j.pool.tasks.next)
    (ev : Signal.Event p worker b m j k u) : Mode u := by
  have keep := fun {w} live off => background (v := w) live low ev off
  cases ev with
  | @select u i tag q grant same live free run =>
    rw [Mode,same]
    refine ⟨h.1,h.2.1,?_⟩
    by_cases main : i = 1
    · exact .inl (free main).1
    rcases h.2.2 with act|⟨v,slot,pc,wait⟩
    · exact .inl act
    exact .inr ⟨_,keep slot main,pc,wait⟩
  | signal notice => exact h.signal notice
  | park checked _ => exact h.sleep checked
  | wake live sent _ =>
    rcases h.2.2 with active|⟨_,_,_,⟨_,bad,_⟩|⟨ready,_⟩⟩
    · rw [active.2.1] at sent; contradiction
    · rw [bad] at sent; contradiction
    exact ⟨h.1,h.2.1,.inl ⟨ready,rfl,h.2.1⟩⟩

#print axioms Mode.active
#print axioms Mode.signal
#print axioms Mode.sleep
#print axioms Mode.kept
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
