import HostTypedExitCriterion
import HostTypedExitMain

/-! An enabled parent exit may be delayed by any finite sequence
    of worker actions. Each running prefix keeps the same parent
    and the same deterministic drop result. The ledger is computed
    against the current cells and the current worker table. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Mutex.Accept Mutex.Accept.Continuous
open Mutex (Start)
namespace ExitFrames

variable {obs : Machine.Obs} {p : Schema.Program} {f : Func}
    {q : Node obs} {r : Pool obs} {s t : S1.Frame} {j : Nat}


variable {base : Driver obs} {x : Node obs} {u : Pool obs}

theorem delayed (reach : Tasks.Reachable base (Tasks.initial 10 x) (.running r))
    (parent : r.tasks.read 1 = some (.live 10 q))
    (done : Tasks.Step base (.running r) (.exit (number 0 .U8)))
    (moves : Tasks.Reachable base (.running r) (.running u)) :
    Tasks.Reachable base (Tasks.initial 10 x) (.running u) ∧
    u.tasks.read 1 = some (.live 10 q) ∧
    Tasks.Step base (.running u) (.exit (number 0 .U8)) := by
  have act := returned parent done
  have retain {state} (go : Tasks.Reachable base (.running r) state) :
      ∀ a, state = .running a →
        Tasks.Reachable base (Tasks.initial 10 x) (.running a) ∧
        a.tasks.read 1 = some (.live 10 q) := by
    induction go with
    | refl =>
      rintro _ y
      cases y
      exact ⟨reach,parent⟩
    | step prior move ih =>
      rintro a rfl
      cases move with
      | @schedule t i tag v _ live fire =>
        obtain ⟨path,current⟩ := ih t rfl
        have valid : t.tasks.Valid (fun _ _ => True) := Tasks.Selection.Terminal.Search.bounded path
        have ne : 1 ≠ i := by
          intro eq
          subst i
          cases current.symm.trans live
          rw [act] at fire
          cases fire with
          | finish work => exact work rfl
        exact ⟨.step path (.schedule live fire),fire.frame ne (valid.2 _ _ current).1.2 current⟩
  obtain ⟨path,live⟩ := retain moves _ rfl
  exact ⟨path,live,.schedule live (by rw [act]; exact .exit rfl)⟩

structure Pending (p : Schema.Program) (base : Driver obs) (r : Pool obs)
    (q : Node obs) (s : S1.Frame) : Prop where
  parent : r.tasks.read 1 = some (.live 10 q)
  enabled : Tasks.Step base (.running r) (.exit (number 0 .U8))
  payment : Settlement p r q s
  released : ∀ j, j = 1 ∨ j = 2 →
    ((result r.cells (written r q s)).read j = none ↔ Idle r ∧ Elsewhere q.aux j)
  collected : Closing q.aux → Idle r →
    result r.cells (written r q s) = (r.cells.put 2 none).put 1 none

theorem pending
    (law : ∀ a, Tasks.Reachable base (Tasks.initial 10 x) (.running a) →
      Tasks.Step base (.running a) (.exit (number 0 .U8)) →
      ∃ v z, a.tasks.read 1 = some (.live 10 v) ∧ Settlement p a v z)
    (reach : Tasks.Reachable base (Tasks.initial 10 x) (.running r))
    (done : Tasks.Step base (.running r) (.exit (number 0 .U8))) :
    ∃ v z, ∀ a, Tasks.Reachable base (.running r) (.running a) → Pending p base a v z := by
  obtain ⟨v,z,parent,first⟩ := law r reach done
  refine ⟨v,z,?_⟩
  intro a go
  obtain ⟨path,live,enabled⟩ := delayed reach parent done go
  obtain ⟨w,y,here,last⟩ := law a path enabled
  cases live.symm.trans here
  obtain ⟨f,slot,left⟩ := first.drops
  obtain ⟨g,index,right⟩ := last.drops
  cases slot.symm.trans index
  cases left.symm.trans right
  have valid : a.tasks.Valid (fun _ _ => True) := Tasks.Selection.Terminal.Search.bounded path
  exact ⟨live,enabled,last,fun _ h => last.criterion (valid.2 _ _ live).1.2 h,last.collect⟩

#print axioms delayed
#print axioms pending
end ExitFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
