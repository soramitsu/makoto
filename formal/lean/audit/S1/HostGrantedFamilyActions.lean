import HostGrantedFamilyFrames

/-! The ordinary scheduler can add one worker, retire one worker,
    or preserve the set of live slots. Joining a completed task
    cannot erase another live slot. This holds for arbitrary
    dispatchers, lock answers, host observations and spawn choices. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {i j h k extra : Nat} {side : Bool} {jobs : List Nat} {r t u : Mutex.Table}
    {q w : Mutex.Start} {m : Mutex.Machine} {o : Heap.Oracle}

abbrev unchanged (r t : Mutex.Table) :=
  ∀ i < r.tasks.next, awake (r.tasks.read i) = awake (t.tasks.read i)

inductive Movement (r t : Mutex.Table) : Prop where
  | idle (next : t.tasks.next = r.tasks.next) (same : unchanged r t)
  | start (next : t.tasks.next = r.tasks.next+1)
      (child : awake (t.tasks.read r.tasks.next) = true) (same : unchanged r t)
  | finish (i : Nat) (v : Raw.Full.Value) (next : t.tasks.next = r.tasks.next)
      (worker : i ∈ workers r) (done : t.tasks.read i = some (.done 14 v))
      (same : ∀ j, j ≠ i → r.tasks.read j = t.tasks.read j)

theorem movement (h : Frames r) (go : Tasks.Step m (.running r) (.running t)) :
    Movement r t := by
  cases go with
  | @schedule _ i tag q _ live fire =>
    obtain ⟨_,lt,_,workerTag⟩ := h.rows.active live
    generalize m.dispatch q = act at fire
    cases fire with
    | @finish v ne =>
      have eq := workerTag ne
      subst tag
      refine Movement.finish i v ?_ ?_ ?_ ?_
      · rfl
      · change i ≠ 1 at ne
        exact active.mpr ⟨lt,by simp [worker,ne,live,awake]⟩
      · simp [Tasks.Table.put]
      intro j other
      simp [Tasks.Table.put,other]
    | spawnYes =>
      apply Movement.start rfl
      · simp [Tasks.Table.push,Tasks.Table.put,Tasks.Pool.resume,awake]
      intro j before
      have earlier : j ≠ r.tasks.next := Nat.ne_of_lt before
      by_cases target : j = i
      · subst j; simp [Tasks.Table.push,Tasks.Table.put,Tasks.Pool.resume,live,earlier,awake]
      simp [Tasks.Table.push,Tasks.Table.put,Tasks.Pool.resume,target,earlier]
    | @join z _ _ _ done =>
      refine Movement.idle ?_ ?_
      · rfl
      intro j _
      by_cases read : j = z
      · subst j; simp [Tasks.Table.put,Tasks.Pool.resume,done,awake]
      by_cases target : j = i
      · subst j; simp [Tasks.Table.put,Tasks.Pool.resume,live,read,awake]
      simp [Tasks.Table.put,Tasks.Pool.resume,target,read]
    | next | host | spawnNo | newCell | intoInner | withLock | atomic =>
      refine Movement.idle ?_ ?_
      · rfl
      intro j _
      by_cases target : j = i
      · subst j
        simp [Tasks.Table.put,Tasks.Pool.resume,Tasks.Pool.replaceCell,live,awake]
      simp [Tasks.Table.put,Tasks.Pool.resume,Tasks.Pool.replaceCell,target]

theorem advances (h : Frames r) (go : Tasks.Step m (.running r) (.running t)) :
    r.tasks.next ≤ t.tasks.next := by
  cases movement h go <;> omega

#print axioms movement
#print axioms advances
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
