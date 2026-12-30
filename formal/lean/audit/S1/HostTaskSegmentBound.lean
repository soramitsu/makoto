import HostTaskVariableRelease

/-! Bound the work between two selections of the main task. A
    checkpoint is required initially and immediately after each
    continuing parent action. Workers need not preserve it. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open Mutex (Start generic)
open Mutex.Accept
open Mutex.Accept.Continuous.Duration
open Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Rounds (Log freshPool)
open Coverage.Transcript.Startup.Offset.Alone (Safe)
variable {q v : Start} {r t u : Mutex.Table} {xs ys : Events}
    {tag : Nat} {act : Mutex.Act}
    {m : Mutex.Machine} {o : Heap.Oracle}

variable {keep : Mutex.Table → Prop}

def room (b : Raw.Budget) (t : Mutex.Table) := (t.tasks.next - 2) * b.steps

def Bounded (m : Mutex.Machine) (b : Raw.Budget) (r : Mutex.Table) : Prop :=
  ∀ t, Tasks.Reachable m (.running r) (.running t) →
    ∀ ys u, Log m t ys u → (ys.map Prod.fst).count 1 = 0 → ys.length ≤ room b t

theorem bounded (law : ListenerRules p b m) (one : Single r) : Bounded m b r := by
  intro t prior ys u ran quiet
  obtain ⟨xs,path⟩ := Rounds.logExists prior
  exact Nat.le_trans (Nat.le_add_right _ _) (law.gap one path ran quiet)

structure Ready (m : Mutex.Machine) (keep : Mutex.Table → Prop) (u : Mutex.Table) : Prop where
  enabled : ∃ z, Tasks.Step m (.running u) z
  noFault : ∀ why, ¬Tasks.Step m (.running u) (.fault why)
  renew : ∀ tag w t, u.tasks.read 1 = some (.live tag w) →
      Tasks.Fire m u 1 tag (m.dispatch w) (.running t) → keep t

def Valid (m : Mutex.Machine) (b : Raw.Budget) (keep : Mutex.Table → Prop) :=
  ∀ t, keep t → ∀ ys u, Log m t ys u → (ys.map Prod.fst).count 1 = 0 →
    ys.length ≤ room b t → Ready m keep u

theorem last (budget : Bounded m b r) (start : keep r) (law : Valid m b keep)
    (ran : Log m r xs u) :
    ∃ t ys, keep t ∧ Tasks.Reachable m (.running r) (.running t) ∧
      Log m t ys u ∧ (ys.map Prod.fst).count 1 = 0 := by
  induction ran with
  | start => exact ⟨r,[],start,.refl,.start,rfl⟩
  | @record s t j g w es path live fire ih =>
    obtain ⟨v,ys,ok,reach,tail,quiet⟩ := ih
    by_cases yes : j = 1
    · subst j
      have good := law v ok ys s tail quiet (budget v reach ys s tail quiet)
      exact ⟨t,[],good.renew _ _ _ live fire,(path.record live fire).reachable,.start,rfl⟩
    refine ⟨v,_,ok,reach,.record tail live fire,?_⟩
    simp [quiet,yes]

theorem ready (budget : Bounded m b r) (start : keep r) (law : Valid m b keep)
    (path : Tasks.Reachable m (.running r) (.running u)) : Ready m keep u := by
  obtain ⟨_,run⟩ := Rounds.logExists path
  obtain ⟨t,ys,ok,prior,tail,quiet⟩ := last budget start law run
  exact law t ok ys u tail quiet (budget t prior ys u tail quiet)


#print axioms bounded
#print axioms last
#print axioms ready
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
