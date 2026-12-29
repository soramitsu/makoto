import HostWorkerEntry

/-! Every successful post-entry scheduling prefix retains the worker
    invariant. The static Core check replaces all per-turn site checks,
    including when the listener retries and new workers are created. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {q v : Start} {m : Mutex.Machine}
    {r t u : Table} {i tag j n : Nat}

open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Log logExists provision)
variable {a : HostBox.Request emptyObs} {minimum slice k start : Nat}
    {o : Heap.Oracle} {xs : Events}

def Active (i tag : Nat) (r : Table) : Prop :=
  ∀ w, r.tasks.read i = some (.live tag w) → InWorker w

theorem keep (prior : i < r.tasks.next) (ne : i ≠ j) (valid : Active i tag r)
    {g : Nat} {act : Mutex.Act} (fire : Tasks.Fire m r j g act (.running t)) :
    Active i tag t := by
  intro w hit
  rcases (frame prior ne fire).2 with same|⟨gone,_⟩
  · exact valid w (same.symm.trans hit)
  rw [gone] at hit
  contradiction

theorem allSchedules (code : layout p = true) (prior : i < r.tasks.next)
    (live : r.tasks.read i = some (.live tag q)) (worker : InWorker q)
    (log : Log (service p a minimum slice b k o) r xs t) :
    Account b i tag q.ctrl.ticks (count i xs) t ∧ Active i tag t := by
  induction log with
  | start =>
    refine ⟨beginAt prior live b,?_⟩
    intro w hit
    cases Option.some.inj (live.symm.trans hit)
    exact worker
  | @record u z j g w ys before active fire ih =>
    rw [counted]
    by_cases own : i = j
    · subst j
      rw [if_pos rfl]
      cases ih.1.tagged active
      have retained := ih.2 w active
      rw [retained.transparent code a minimum slice b k o] at fire
      exact ⟨ih.1.own active fire,fun _ hit => stable code retained fire hit⟩
    rw [if_neg own,Nat.add_zero]
    exact ⟨ih.1.other own fire,keep ih.1.1 own ih.2 fire⟩

theorem allProvisioned (code : layout p = true) (prior : i < r.tasks.next)
    (live : r.tasks.read i = some (.live tag q)) (prepared : provision p b v = some q)
    (log : Log (service p a minimum slice b k o) r xs t) :
    Account b i tag 1 (count i xs) t ∧ Active i tag t := by
  obtain ⟨worker,time,_⟩ := provisionedWorker prepared
  have paid := allSchedules code prior live worker log
  rw [time] at paid
  exact paid

theorem everyReachable (code : layout p = true) (prior : i < r.tasks.next)
    (live : r.tasks.read i = some (.live tag q)) (worker : InWorker q)
    (path : Tasks.Reachable (service p a minimum slice b k o) (.running r) (.running t)) :
    Active i tag t := by
  obtain ⟨_,log⟩ := logExists path
  exact (allSchedules code prior live worker log).2

#print axioms keep
#print axioms allSchedules
#print axioms allProvisioned
#print axioms everyReachable

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
