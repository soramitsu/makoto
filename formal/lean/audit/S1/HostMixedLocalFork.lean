import HostMixedLocalLaunch

/-! Split the first offer before choosing task invariants. Refusal and
    admission may use different specifications. The only fresh task
    identifier in the admission branch is the actual identifier two. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Answers.Local
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {a : HostBox.Request emptyObs}
    {m : Mutex.Machine} {s : Clock.Setup} {spec : Contract} {worker : Raw.Budget}
    {d : Clock.Delivery} {r : Mutex.Table} {minimum slice : Nat}

structure Branch (m : Mutex.Machine) (s : Clock.Setup) (d : Clock.Delivery)
    (grant : Bool) (spec : Contract) : Prop where
  parent : spec.frame 10 (Mutex.Accept.back d.issued (if grant then some 2 else none))
  child : grant = true → spec.frame 14 d.child
  mutex : spec.cell 2 s.mu
  atomic : spec.cell 3 s.count
  rules : Tasks.AllGoals m spec
  closed : ∀ tag q, spec.frame tag q → ∀ w, ¬ Source q w

theorem branchValid {g : Bool} (h : Branch m s d g spec) :
    Tasks.Pool.Valid spec 10 (resultPool s.before d.issued d.child g) := by
  constructor
  · cases g
    · have row := s.alone.resume (Mutex.Accept.back d.issued none)
      refine ⟨by show 1 ≤ 2; decide,?_⟩
      intro i x live
      change (s.before.resume 1 10 (Mutex.Accept.back d.issued none)).tasks.read i = some x at live
      by_cases hi : i = 1
      · subst i
        rw [row.1] at live
        cases live
        exact ⟨by show 1 ≤ 1 ∧ 1 < 2; decide,fun _ => rfl,h.parent⟩
      rw [row.2 _ hi] at live
      contradiction
    · have row := d.pair s
      refine ⟨by show 1 ≤ 3; decide,?_⟩
      intro i x live
      change (d.fork s).tasks.read i = some x at live
      by_cases first : i = 1
      · subst i
        rw [row.parent] at live
        cases live
        exact ⟨by show 1 ≤ 1 ∧ 1 < 3; decide,fun _ => rfl,h.parent⟩
      by_cases second : i = 2
      · subst i
        rw [row.worker] at live
        cases live
        exact ⟨by show 1 ≤ 2 ∧ 2 < 3; decide,fun impossible => (first impossible).elim,h.child rfl⟩
      rw [row.vacant _ first second] at live
      contradiction
  · cases g <;> exact ((Tasks.Table.valid_empty _).push h.mutex).push h.atomic

theorem branchState {g : Bool} {z : PoolState emptyObs}
    (h : Branch m s d g spec)
    (path : Tasks.Reachable m (.running (resultPool s.before d.issued d.child g)) z) :
    Tasks.State.valid spec 10 z := by
  induction path with
  | refl => exact branchValid h
  | step _ step ih => exact step.preserves h.rules ih

def Both (m : Mutex.Machine) (s : Clock.Setup) (d : Clock.Delivery) :=
  ∀ g : Bool, ∃ law, Branch m s d g law

theorem splitRun {z : PoolState emptyObs}
    (offer : m.dispatch s.launch = .spawn 14 d.child (Mutex.Accept.back d.issued))
    (both : Both m s d)
    (path : Tasks.Reachable m (.running (Guard.launch s)) z) :
    z = .running (Guard.launch s) ∨
      ∃ law, Tasks.State.valid law 10 z ∧
        ∀ tag q, law.frame tag q → ∀ w, ¬ Source q w := by
  rcases front path with same|⟨u,step,tail⟩
  · exact .inl same
  right
  rcases (Choices.forkStep (s.alone.row offer)).mp step with denied|given
  · obtain ⟨law,h⟩ := both false
    rw [denied] at tail
    exact ⟨law,branchState h tail,h.closed⟩
  obtain ⟨law,h⟩ := both true
  rw [given] at tail
  exact ⟨law,branchState h tail,h.closed⟩

#print axioms branchValid
#print axioms branchState
#print axioms splitRun
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Answers.Local
