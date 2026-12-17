/- Windows services scheduler, one distinguished task and arbitrary peers.
   Wait/ReleaseSemaphore and tasks_lock critical sections are linearized.
   An idle thread may be unstarted, waiting on the host, or finished.
   A disk registration is not evidence of a pending or aborted I/O request. -/
import Std

namespace Windows.Scheduler

inductive Phase where
  | idle | running | disk | resolving | transferring | draining
  deriving DecidableEq

structure Task where
  phase : Phase
  stopped : Bool

inductive Event where
  | enter | leave | register | unregister
  | cancel (attemptDisk : Bool)
  | submit | queued | requestCancel | complete

-- Atomic actions on one task and the number of available worker permits.
-- The cancellation event is manual-reset. A pending request can complete
-- normally even if its cancellation was requested.
inductive Step : Task → Nat → Event → Task → Nat → Prop where
  | enter : Step ⟨.idle, c⟩ (n+1) .enter ⟨.running, c⟩ n
  | leave : Step ⟨.running, c⟩ n .leave ⟨.idle, c⟩ (n+1)
  | register : Step ⟨.idle, false⟩ n .register ⟨.disk, false⟩ n
  | unregister : Step ⟨.disk, c⟩ n .unregister ⟨.idle, c⟩ n
  | cancel : Step ⟨p, c⟩ n (.cancel (decide (p = .disk))) ⟨p, true⟩ n
  | submit : Step ⟨.idle, c⟩ n .submit ⟨.resolving, c⟩ n
  -- A cancellation may have arrived after the sticky check and before
  -- submission. Disarming synchronous cancellation leaves it observable.
  | queued : Step ⟨.disk, c⟩ n .queued ⟨.transferring, c⟩ n
  -- Also drain after a failed wait, even without a task cancellation.
  | requestCancel : Step ⟨.resolving, c⟩ n .requestCancel ⟨.draining, c⟩ n
  | cancelIO : Step ⟨.transferring, c⟩ n .requestCancel ⟨.draining, c⟩ n
  | transferred : Step ⟨.transferring, c⟩ n .complete ⟨.idle, c⟩ n
  | resolved : Step ⟨.resolving, c⟩ n .complete ⟨.idle, c⟩ n
  | drained : Step ⟨.draining, c⟩ n .complete ⟨.idle, c⟩ n

-- Any peer can take a step between any two actions in the observed trace.
-- Peers share the semaphore, but each owns its own registration and event.
inductive History : Task → List Task → Nat → List Event → Task → List Task → Nat → Prop where
  | done : History t peers n [] t peers n
  | own (step : Step t n e u m) (rest : History u peers m es v final k) :
      History t peers n (e :: es) v final k
  | peer (step : Step x n e y m) (rest : History t (l ++ y :: r) m es v final k) :
      History t (l ++ x :: r) n es v final k

def held (t : Task) : Nat := if t.phase = .running then 1 else 0
def busy (ts : List Task) : Nat := (ts.map held).sum

private theorem Step.balance (h : Step t n e u m) : held t + n = held u + m := by
  cases h <;> simp [held, Nat.add_comm]

theorem History.conserves (h : History t peers n es v final k) :
    busy (v :: final) + k = busy (t :: peers) + n := by
  induction h with
  | done => rfl
  | own step _ ih | peer step _ ih =>
    have eq := step.balance
    simp only [busy, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at ih ⊢
    omega

theorem History.worker_bound (h : History ⟨.idle, false⟩ (List.replicate count ⟨.idle, false⟩)
    workers es v final k) : busy (v :: final) ≤ workers := by
  have eq := h.conserves
  simp [busy, held] at eq ⊢
  omega

-- Once the event is set, even leaving and re-entering the worker pool
-- cannot enable a new registration. An existing transfer can finish.
theorem History.sticky (h : History t peers n es v final k) (stop : t.stopped = true) :
    v.stopped = true ∧ Event.register ∉ es := by
  induction h with
  | done => exact ⟨stop, by simp⟩
  | peer _ _ ih => exact ih stop
  | own step _ ih =>
    cases step <;> simp_all

-- A cancellation cannot target a different synchronous call between
-- disarming a transfer and the next registration (e.g. event teardown).
theorem History.disarmed (h : History t peers n es v final k) (off : t.phase ≠ .disk)
    (none : Event.register ∉ es) : v.phase ≠ .disk ∧ Event.cancel true ∉ es := by
  induction h with
  | done => exact ⟨off, by simp⟩
  | peer _ _ ih => exact ih off none
  | own step _ ih =>
    cases step <;> simp_all

def pending (t : Task) : Prop :=
  t.phase = .resolving ∨ t.phase = .transferring ∨ t.phase = .draining

-- Completion is required before releasing the stack-owned request or
-- returning to a worker, including when cancellation won the first wait.
theorem History.waits_for_completion (h : History t peers n es v final k)
    (start : pending t) (missing : Event.complete ∉ es) :
    pending v ∧ Event.enter ∉ es := by
  induction h with
  | done => exact ⟨start, by simp⟩
  | peer _ _ ih => exact ih start missing
  | own step _ ih =>
    cases step <;> simp_all [pending]

-- If the synchronous cancellation missed the submission window, there
-- cannot be a return to a worker, another interruption of this thread or
-- loss of the sticky event before the file request has completed.
theorem History.after_missed_cancel
    (h : History ⟨.transferring, true⟩ peers n es v final k)
    (missing : Event.complete ∉ es) :
    pending v ∧ v.stopped = true ∧ Event.enter ∉ es ∧ Event.cancel true ∉ es := by
  have stop := h.sticky rfl
  have wait := h.waits_for_completion (Or.inr (Or.inl rfl)) missing
  exact ⟨wait.1, stop.1, wait.2, (h.disarmed (by decide) stop.2).2⟩

-- BEFORE_SUBMIT in scheduler.c. The outstanding request completes only
-- after the task has observed cancellation and requested CancelIoEx.
example : History ⟨.running, false⟩ [] 0
    [.leave, .register, .cancel true, .queued, .requestCancel, .complete, .enter]
    ⟨.running, true⟩ [] 0 :=
  .own .leave (.own .register (.own .cancel (.own .queued
    (.own .cancelIO (.own .drained (.own .enter .done))))))

-- A one-worker execution: another thread takes the permit during the
-- suspended lookup and gives it back before the target resumes.
example : History ⟨.running, false⟩ [⟨.idle, false⟩] 0
    [.leave, .submit, .cancel false, .requestCancel, .complete, .enter]
    ⟨.running, true⟩ [⟨.idle, false⟩] 0 :=
  .own .leave (.own .submit (.peer (l := []) .enter (.own .cancel
    (.own .requestCancel (.own .drained (.peer (l := []) .leave (.own .enter .done)))))))

end Windows.Scheduler
