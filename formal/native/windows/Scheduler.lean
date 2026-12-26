/- Windows services scheduler, one distinguished task and arbitrary peers.
   Wait/ReleaseSemaphore and tasks_lock critical sections are linearized.
   An idle thread may be unstarted, waiting on the host, or finished.
   A disk registration is not evidence of a pending or aborted I/O request. -/
import Std

namespace Windows.Scheduler

inductive Phase where
  | idle | running | disk | resolving | transferring | draining | signalled | closing
  deriving DecidableEq

structure Task where
  phase : Phase
  stopped : Bool

inductive Event where
  | enter | leave | register | unregister
  | cancel (attemptDisk : Bool)
  | submit | queued | requestCancel | drain | complete | close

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
  | transferred : Step ⟨.transferring, c⟩ n .drain ⟨.signalled, c⟩ n
  | drained : Step ⟨.draining, c⟩ n .drain ⟨.signalled, c⟩ n
  -- An uncancelled lookup may finish on the original multiple-object wait.
  | resolved : Step ⟨.resolving, c⟩ n .complete ⟨.closing, c⟩ n
  | result : Step ⟨.signalled, c⟩ n .complete ⟨.closing, c⟩ n
  | close : Step ⟨.closing, c⟩ n .close ⟨.idle, c⟩ n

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
  t.phase = .resolving ∨ t.phase = .transferring ∨ t.phase = .draining ∨ t.phase = .signalled

-- Completion is required before releasing the stack-owned request or
-- returning to a worker, including when cancellation won the first wait.
theorem History.waits_for_completion (h : History t peers n es v final k)
    (start : pending t) (missing : Event.complete ∉ es) :
    pending v ∧ Event.enter ∉ es ∧ Event.close ∉ es := by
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
  exact ⟨wait.1, stop.1, wait.2.1, (h.disarmed (by decide) stop.2).2⟩

-- Once an asynchronous cancellation is requested, a successful wait
-- must precede result retrieval, event disposal and worker reentry.
theorem History.must_drain (h : History t peers n es v final k)
    (waiting : t.phase = .draining) (missing : Event.drain ∉ es) :
    v.phase = .draining ∧ Event.complete ∉ es ∧ Event.close ∉ es ∧ Event.enter ∉ es := by
  induction h with
  | done => exact ⟨waiting, by simp⟩
  | peer _ _ ih => exact ih waiting missing
  | own step _ ih => cases step <;> simp_all

theorem History.must_close (h : History t peers n es v final k)
    (waiting : pending t ∨ t.phase = .closing) (missing : Event.close ∉ es) :
    (pending v ∨ v.phase = .closing) ∧ Event.enter ∉ es := by
  induction h with
  | done => exact ⟨waiting, by simp⟩
  | peer _ _ ih => exact ih waiting missing
  | own step _ ih => cases step <;> simp_all [pending]

-- Wire alphabet of scheduler.c. A cancel targets the observed task even
-- though the caller of SetEvent is the root. The root's own semaphore
-- operations are recorded separately and share the same permit count.
def encode : Event → Char
  | .enter => 'E' | .leave => 'L' | .register => 'R' | .unregister => 'U'
  | .cancel true => 'C' | .cancel false => 'c'
  | .submit => 'S' | .queued => 'Q' | .requestCancel => 'A'
  | .drain => 'D' | .complete => 'F' | .close => 'X'

inductive Record : Task → Task → Nat → List Char → Task → Task → Nat → Prop where
  | done : Record t p n [] t p n
  | own (step : Step t n e u m) (rest : Record u p m cs v q k) :
      Record t p n (encode e :: cs) v q k
  | enter (step : Step p n .enter r m) (rest : Record t r m cs v q k) :
      Record t p n ('e' :: cs) v q k
  | leave (step : Step p n .leave r m) (rest : Record t r m cs v q k) :
      Record t p n ('l' :: cs) v q k

-- No unlogged peer steps may be used to construct a Record. The
-- corresponding History hides exactly the two root semaphore operations.
theorem Record.history (h : Record t p n cs v q k) :
    ∃ es, History t [p] n es v [q] k ∧
      es.map encode = cs.filter (fun c => c != 'e' && c != 'l') := by
  induction h with
  | done => exact ⟨[], .done, rfl⟩
  | own step _ ih =>
    obtain ⟨es, run, he⟩ := ih
    refine ⟨_ :: es, .own step run, ?_⟩
    cases step <;> simp [encode, he]
    split <;> simp
  | enter step _ ih | leave step _ ih =>
    obtain ⟨es, run, he⟩ := ih
    exact ⟨es, .peer (l := []) step run, he⟩

def Accepted (line : List Char) (stopped : Bool) : Prop :=
  Record ⟨.idle, false⟩ ⟨.running, false⟩ 0 line
    ⟨.idle, stopped⟩ ⟨.running, false⟩ 0

end Windows.Scheduler
