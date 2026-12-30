import HostMixedLocalRejected

/-! A local invariant at the retry site suffices for the denial
    branch. Only the charged counter and the next parent are live
    there besides the unchanged mutex. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Answers.Local
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {a : HostBox.Request emptyObs}
    {s : Clock.Setup} {worker : Raw.Budget} {d : Clock.Delivery} {minimum slice : Nat}
    {m : Mutex.Machine} {spec : Contract} {r : Mutex.Table}
    {y : Clock.Denial}

structure Retry (m : Mutex.Machine) (s : Clock.Setup) (y : Clock.Denial)
    (spec : Contract) : Prop where
  parent : spec.frame 10 y.next
  mutex : spec.cell 2 s.mu
  atomic : spec.cell 3 (EchoCounter.word 1)
  rules : Tasks.AllGoals m spec
  closed : ∀ tag q, spec.frame tag q → ∀ w, ¬ Source q w

theorem retryValid (h : Clock.Denied bs p a s worker d y)
    (ok : Retry m s y spec) : Tasks.Pool.Valid spec 10 (y.table s d) := by
  obtain ⟨_,solo,first,second,size⟩ := h.ready
  constructor
  · refine ⟨by show 1 ≤ 2; decide,?_⟩
    intro i x row
    by_cases main : i = 1
    · subst i
      rw [solo.1] at row
      cases row
      exact ⟨by show 1 ≤ 1 ∧ 1 < 2; decide,fun _ => rfl,ok.parent⟩
    rw [solo.2 _ main] at row
    contradiction
  refine ⟨by rw [size]; decide,?_⟩
  intro i c row
  by_cases left : i = 1
  · subst i
    rw [first] at row
    cases row
    exact ⟨by rw [size]; decide,ok.mutex⟩
  by_cases right : i = 2
  · subst i
    rw [second] at row
    cases row
    exact ⟨by rw [size]; decide,ok.atomic⟩
  have absent : (y.table s d).cells.read i = none := by
    simp [Clock.Denial.table,Clock.Denial.raised,EchoCounter.after,Tasks.Pool.replaceCell,
      Tasks.Pool.resume,Clock.Denial.returned,Clock.Delivery.rejected,resultPool,
      Clock.Setup.before,Clock.Setup.table,Clock.installed,Clock.pool,Tasks.Table.put,
      Tasks.Table.push,Tasks.Table.empty,left,right]
  rw [absent] at row
  contradiction

def Rejoins (m : Mutex.Machine) (s : Clock.Setup) (d : Clock.Delivery) (y : Clock.Denial) :=
  (∃ deniedLaw, Retry m s y deniedLaw) ∧ (∃ admittedLaw, ActivePair m s d admittedLaw)

theorem afterChoice (h : Clock.Denied bs p a s worker d y) (size : 5 ≤ slice)
    (scope : inspect p = true) (paid : 83 ≤ minimum ∨ 14 ≤ slice)
    (plans : Rejoins (Clock.renew p a minimum slice worker) s d y) :
    SafeFrom p a (Clock.renew p a minimum slice worker) (Guard.launch s) := by
  let run := Clock.renew p a minimum slice worker
  obtain ⟨⟨_,negative⟩,positive⟩ := plans
  have no := denied h size paid (resting scope (retryValid h negative) negative.rules negative.closed)
  obtain ⟨_,yes⟩ := (pairIff (minimum := minimum) (slice := slice)
    h.prepared (by omega) h.fixed).mpr positive
  have go : SafeFrom p a run (d.fork s) :=
    resting scope (branchValid yes) yes.rules yes.closed
  have offer := h.prepared.newOffer size minimum
  have next : ∀ u, Tasks.Step run (.running (Guard.launch s)) u →
      ∃ t, u = .running t ∧ SafeFrom p a run t := by
    intro u step
    rcases (Choices.forkStep (s.alone.row offer)).mp step with left|right
    · exact ⟨_,left,no⟩
    exact ⟨_,right,go⟩
  constructor
  · intro why path
    rcases front path with bad|⟨u,step,tail⟩
    · contradiction
    obtain ⟨t,rfl,clean⟩ := next u step
    exact clean.1 why tail
  intro v path
  rcases front path with start|⟨u,step,tail⟩
  · cases start
    apply one s.alone
    cases hit : queryAt p a s.launch with
    | none => rfl
    | some w =>
      obtain ⟨_,act,_⟩ := price (by omega : 0 < slice) hit minimum worker
      rw [offer] at act
      contradiction
  obtain ⟨t,rfl,clean⟩ := next u step
  exact clean.2 _ tail

#print axioms retryValid
#print axioms afterChoice
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Answers.Local
