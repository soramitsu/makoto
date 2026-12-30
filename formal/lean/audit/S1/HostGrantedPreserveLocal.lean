import HostGrantedPreserveFrames

/-! Stitch local frame obligations together along arbitrary schedules.
    Fresh workers are covered by the birth argument. Previously issued
    workers need the postcondition of their own dispatch alone. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {i j h k extra : Nat} {side : Bool} {jobs : List Nat} {r t u : Mutex.Table}
    {q w : Mutex.Start} {m : Mutex.Machine} {o : Heap.Oracle}

variable {p : Schema.Program} {tag : Nat} {a : Mutex.Table} {v : Mutex.Start}

def Issues (p : Schema.Program) (m : Mutex.Machine) :=
  ∀ q, Rounds.BirthAction p q (m.dispatch q)

theorem resumed (rule : Issues p m) (born : Launched m) (active : Frames r)
    (live : r.tasks.read i = some (.live tag q))
    (fired : Tasks.Fire m r i tag (m.dispatch q) (.running t))
    (post : ∀ v, t.tasks.read i = some (.live tag v) → Own i v) :
    Frames t := by
  have low := active.rows.cursor
  have changed := Rounds.mutation (rule q) (active.rows.active live).2.1 fired
  apply frames (changed.forward active.rows live)
  intro j tt w seen
  by_cases same : j = i
  · subst j
    rcases changed.active with ⟨_,ok⟩|⟨_,_,ok⟩ <;> rw [ok] at seen
    · cases seen; exact post _ ok
    cases seen
  by_cases first : j = r.tasks.next
  · subst j
    rcases changed.next with ⟨_,eq⟩ | ⟨_,_,_,op,_,made⟩
    · rw [eq,active.rows.empty _ (Nat.le_refl _)] at seen
      cases seen
    rw [made] at seen
    cases seen
    exact ⟨born op,fun h => by omega⟩
  rw [changed.kept j same first] at seen
  exact active.prepared seen

theorem stable (h : Frames a) (rule : Issues p m) (born : Launched m)
    (parent : Returns m a 1) (workers : ∀ i, 2 ≤ i → Returns m a i) :
    Stable m a := by
  intro t path
  apply Frames.accepted
  generalize eq : Tasks.State.running t = x at path
  induction path generalizing t with
  | refl => cases eq;exact h
  | @step y z prior go ih =>
    subst z
    cases go with
    | @schedule _ i tag q _ live fire =>
      have before := ih _ rfl
      apply resumed rule born before live fire
      intro v ok
      have pos := (before.rows.active live).1
      by_cases main : i = 1
      · subst i
        exact parent prior before live fire ok
      exact workers i (by omega) prior before live fire ok

#print axioms resumed
#print axioms stable
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
