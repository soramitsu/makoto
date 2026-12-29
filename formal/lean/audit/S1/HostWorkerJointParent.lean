import HostWorkerJointFault

/-! Classify the main task as well as workers. A fault in the
    ordinary table must be a parked task, a verified park or a
    delivered wake. An unrelated computation error cannot pass. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open Listener
open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Roster freshPool)
open Mutex.Accept.Continuous.Duration (ListenerRules)
variable {m : Mutex.Machine} {s t u : Joint} {w : Start} {d : Raw.Budget}
    {k : Choice} {ks : List Choice} {xs : List Nat}
    {minimum slice : Nat} {a : HostBox.Request HostReserve.VC.Package.Echo.Parent.emptyObs}

variable {tag : Nat} {why : Raw.Full.Fault}

def Pending (p : Schema.Program) (d : Raw.Budget) (s : Joint) :=
  suspended s 1 = true ∨
  (∃ t, sleep p d s 0 = some t ∧ Slept p d s t) ∨
  (∃ t, resume p d s = some t ∧ ∃ q u x,
    s.pool.tasks.read 1 = some (.live 10 q) ∧ s.main.wake = some x ∧
    Positive.Retried p d q x u)

theorem returnClean (live : s.pool.tasks.read 1 = some (.live tag w))
    (ok : zero p d m s = true) : ¬ Tasks.Fire m s.pool 1 tag (m.dispatch w) (.fault why) := by
  have step := (returns ok).2.2
  cases step with
  | schedule main fire =>
    generalize h : m.dispatch _ = act at fire
    cases fire with
    | exit atMain =>
      subst_vars
      cases live.symm.trans main
      rw [h]
      intro fault
      cases fault

theorem parentFault (origin : Origins p b m) (ready : Ready p b d m s)
    (live : s.pool.tasks.read 1 = some (.live tag w))
    (fire : Tasks.Fire m s.pool 1 tag (m.dispatch w) (.fault why)) : Pending p d s := by
  have check := ready.1 1 tag w live
  simp only [answered,beq_self_eq_true,Bool.true_and,Bool.or_eq_true,Option.isSome_iff_exists,
    List.all_eq_true] at check
  rcases check with ((off|((stop|park)|awake))|posted)|all
  · exact .inl off
  · exact (returnClean live stop fire).elim
  · obtain ⟨t,hit⟩ := park
    exact .inr (.inl ⟨t,hit,slept hit⟩)
  · obtain ⟨t,hit⟩ := awake
    obtain ⟨q,u,x,read,got,ran,_⟩ := resumed hit
    exact .inr (.inr ⟨t,hit,q,u,x,read,got,ran⟩)
  · obtain ⟨_,hit⟩ := posted
    exact ((signalled hit).worker rfl).elim
  have mem : false ∈ Segments.grants (m.dispatch w) := by
    cases m.dispatch w <;> simp [Segments.grants]
  obtain ⟨_,ok⟩ := all false mem
  exact (ordinaryClean origin live fire ok).elim


#print axioms returnClean
#print axioms parentFault
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree
