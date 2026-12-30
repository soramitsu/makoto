import HostMixedShutdownJointPlain

/-! Recover every ordinary running successor. The task rule can
    use an arbitrary lock oracle. Its result agrees with the joint
    selection by the listener origin theorem. Both spawn choices
    are preserved. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {level minimum slice : Nat}
    {worker caller : Raw.Budget} {o : Heap.Oracle} {m : Mutex.Machine}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
variable {j u : Signal.Joint} {n added : Nat} {xs : List Nat} {ks : List Turn}

namespace Projection
open Offset.Alone (Safe)
variable {i tag : Nat} {yes : Bool} {v : Mutex.Start}
    {b : Raw.Budget} {s t : Mutex.Table} {z : PoolState emptyObs}

structure Ordinary (p : Schema.Program) (worker b : Raw.Budget) (m : Mutex.Machine)
    (j : Signal.Joint) : Prop where
  ready : Signal.Tree.Ready p worker b m j
  active : ¬ Signal.Tree.Pending p b j
  quiet : ∀ i, Signal.notify p worker m j i = none

theorem waking (ok : Signal.resume p b j = some u) : Signal.Tree.Pending p b j := by
  obtain ⟨q,t,x,live,got,ran,_⟩ := Signal.resumed ok
  exact .inr (.inr ⟨u,ok,q,t,x,live,got,ran⟩)

theorem Ordinary.moves (h : Ordinary p worker b m j) (origin : Signal.Origins p worker m) :
    ∃ z, Tasks.Step m (.running j.pool) z := by
  rcases h.ready.2 with stop | ⟨k,t,go⟩
  · exact ⟨_,(Signal.returns stop).2.2⟩
  cases k with
  | select => exact ⟨_,rawStep origin go⟩
  | signal i =>
    rw [Signal.step,h.quiet i] at go
    contradiction
  | park now =>
    rw [Signal.step,Signal.Tree.timeless p b j now] at go
    exact False.elim (h.active (.inr (.inl ⟨_,go,Signal.slept go⟩)))
  | wake => exact False.elim (h.active (waking go))

theorem Ordinary.noFault (h : Ordinary p worker b m j) (origin : Signal.Origins p worker m)
    {err : Raw.Full.Fault} (bad : Tasks.Step m (.running j.pool) (.fault err)) : False := by
  cases bad with
  | @schedule _ i tag q _ live fire =>
    rcases Signal.Tree.reasons origin h.ready i tag q err live fire with
      ⟨_,active⟩ | ⟨_,_,_,hit,_⟩
    · exact h.active active
    rw [h.quiet i] at hit
    contradiction

theorem noReturn (slot : j.pool.tasks.read 1 = some (.live tag v))
    (hit : Tasks.Fire m j.pool 1 tag (m.dispatch v) (.running t))
    (stop : Signal.zero p b m j = true) : False := by
  cases (Signal.returns stop).2.2 with
  | schedule main fire =>
    generalize h : m.dispatch _ = act at fire
    cases fire with
    | exit atMain =>
      subst_vars
      cases slot.symm.trans main
      rw [h] at hit
      cases hit with
      | finish other => exact other rfl

theorem Ordinary.free (h : Ordinary p worker b m j)
    (live : j.pool.tasks.read i = some (.live tag v))
    (fire : Tasks.Fire m j.pool i tag (m.dispatch v) (.running t)) :
    Signal.available j i v = true := by
  by_cases main : i = 1
  · subst i
    have answered := h.ready.1 1 tag v live
    simp only [Signal.Tree.answered,beq_self_eq_true,Bool.true_and,h.quiet 1,Bool.or_eq_true,
      Option.isSome_iff_exists,List.all_eq_true] at answered
    rcases answered with ((off|((stop|park)|awake))|posted)|all
    · exact False.elim (h.active (.inl off))
    · exact False.elim (noReturn live fire stop)
    · obtain ⟨_,go⟩ := park
      exact False.elim (h.active (.inr (.inl ⟨_,go,Signal.slept go⟩)))
    · obtain ⟨_,go⟩ := awake
      exact False.elim (h.active (waking go))
    · obtain ⟨_,impossible⟩ := posted
      contradiction
    have mem : false ∈ Listener.Segments.grants (m.dispatch v) := by
      cases m.dispatch v <;> simp [Listener.Segments.grants]
    obtain ⟨_,ok⟩ := all false mem
    simp only [Signal.turn,live,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at ok
    exact ok.choose_spec.1
  simp [Signal.available,main]

theorem Ordinary.running (h : Ordinary p worker b m j)
    (origin : Signal.Origins p worker m) (hit : Tasks.Step m (.running j.pool) (.running t)) :
    ∃ i yes, Signal.turn p worker m j i yes = some ⟨t,j.main⟩ := by
  cases hit with
  | @schedule _ i tag q _ slot fire =>
    obtain ⟨yes,found⟩ := Listener.Segments.recover origin fire
    exact ⟨i,yes,by simp [Signal.turn,slot,h.free slot fire,found,guard]⟩

#print axioms waking
#print axioms Ordinary.moves
#print axioms Ordinary.noFault
#print axioms noReturn
#print axioms Ordinary.free
#print axioms Ordinary.running
end Projection
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
