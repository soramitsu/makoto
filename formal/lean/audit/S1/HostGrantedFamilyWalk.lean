import HostGrantedFamilyLift
import HostTaskCoverageReplay

/-! A lifecycle invariant need mention only the current live
    frames. Reachability already enforces finite task indices.
    Alternatively recover the same hypothesis along an actual
    replay, one state at a time. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {i j h k extra : Nat} {side : Bool} {jobs : List Nat} {r t u : Mutex.Table}
    {q w : Mutex.Start} {m : Mutex.Machine} {o : Heap.Oracle}
abbrev Recorded (r : Mutex.Table) := r.tasks.Valid (fun _ _ => True)

def Stable (m : Mutex.Machine) (r : Mutex.Table) :=
  ∀ t, Tasks.Reachable m (.running r) (.running t) → scan t = true

theorem advance (known : Recorded r) (go : Tasks.Step m (.running r) (.running t)) :
    Recorded t := Tasks.Selection.Terminal.Search.preserve
      (s := .running r) (out := .running t) known go

theorem ready (known : Recorded r) (all : Stable m r)
    (live : Tasks.Reachable m (.running r) (.running t)) : Path m r t := by
  suffices Recorded t ∧ Path m r t from this.2
  generalize eq : Tasks.State.running t = x at live
  induction live generalizing t with
  | refl =>
    cases eq
    exact ⟨known,.start (checked known (all _ .refl))⟩
  | @step y z prior go ih =>
    subst z
    cases go with
    | schedule active fire =>
      obtain ⟨finite,earlier⟩ := ih rfl
      have valid := advance finite (.schedule active fire)
      exact ⟨valid,.step earlier (.schedule active fire)
        (checked valid (all _ (.step prior (.schedule active fire))))⟩

abbrev Choices := List (Nat × Bool)

def play (m : Mutex.Machine) : Mutex.Table → Choices → Option Mutex.Table
  | r,[] => some r
  | r,d::ds => do
    let .running t ← execute m (.running r) [d] | none
    guard (scan t)
    play m t ds

variable {ds : Choices}

theorem single {d : Nat × Bool} (h : execute m (.running r) [d] = some (.running t)) :
    Tasks.Step m (.running r) (.running t) := by
  simp only [execute,List.map_cons,List.map_nil,Tasks.Selection.Terminal.play,
    Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨_,step,rfl⟩ := h
  exact fired step

theorem continued (known : Recorded t) (prior : Path m r t)
    (ok : play m t ds = some u) : Path m r u := by
  induction ds generalizing t with
  | nil => cases ok; exact prior
  | cons d ds ih =>
    rw [play] at ok
    obtain ⟨x,hit,rest⟩ := Option.bind_eq_some_iff.mp ok
    cases x with
    | exit | fault => contradiction
    | running z =>
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at rest
      obtain ⟨_,yes,more⟩ := rest
      have go := single hit
      have finite := advance known go
      exact ih finite (.step prior go (checked finite yes)) more

#print axioms ready
#print axioms advance
#print axioms single
#print axioms continued
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
