import audit.NativeProof.EchoHost

/-! The send_all loop of examples/0.2/echo. A finite stream is a sequence
of host replies, with no promise that a pending call will ever return.
An impossible reply to a requested window invalidates the run. -/
namespace NativeProof.EchoTrace.Delivery

structure Write where
  conn : Int
  buffer : Bytes
  start : Nat
  requested : Nat
  deadline : Nat
  returned : Int
  deriving DecidableEq, Repr

def Write.host (w : Write) : Host.Call :=
  ⟨w.conn.toNat, true, w.buffer, w.start, w.requested, w.returned⟩

def request (conn : Int) (buf : Bytes) (k sent : Nat) (n : Int) : Write :=
  ⟨conn, buf, sent, k - sent, 18446744073709551615, n⟩

inductive Status where
  | drained | stopped | waiting
  deriving DecidableEq, Repr

structure Outcome where
  status : Status
  sent : Nat
  calls : List Write
  remaining : List Int
  deriving DecidableEq, Repr

def Outcome.attempts (r : Outcome) := r.calls.length

def Outcome.last (r : Outcome) := (r.calls.getLast?.map Write.returned).getD 0

def Outcome.output (r : Outcome) := r.calls.flatMap fun w => Host.transferred w.host

def Outcome.acknowledged (r : Outcome) := r.output.length

/-- The 0.2 os_send contract plus the machine result type. Zero is allowed. -/
abbrev allowed (requested : Nat) (n : Int) : Prop :=
  -4095 ≤ n ∧ n ≤ 9223372036854775807 ∧ n.toNat ≤ requested

def loop (conn : Int) (buf : Bytes) (k sent : Nat) (calls : List Write)
    (replies : List Int) : Option Outcome :=
  if sent < k then
    match replies with
    | [] => some ⟨.waiting, sent, calls, []⟩
    | n :: tail =>
      if allowed (k - sent) n then
        let next := calls ++ [request conn buf k sent n]
        if n ≤ 0 then some ⟨.stopped, sent, next, tail⟩
        else loop conn buf k (sent + n.toNat) next tail
      else none
  else some ⟨.drained, sent, calls, replies⟩

def sendAll (conn : Int) (buf : Bytes) (k : Nat) (replies : List Int) : Option Outcome :=
  loop conn buf k 0 [] replies

/-- The exact order of successful writes, with each offset determined by
the sum of the preceding acknowledgements. -/
inductive Writes (conn : Int) (buf : Bytes) (k : Nat) : List Write → Nat → Prop where
  | start : Writes conn buf k [] 0
  | advance {calls sent n} (prior : Writes conn buf k calls sent) (room : sent < k)
      (ok : allowed (k - sent) n) (positive : 0 < n) :
      Writes conn buf k (calls ++ [request conn buf k sent n]) (sent + n.toNat)

/-- A zero or error is a real, final attempt. Waiting has no such reply.
Only a complete drain can leave the loop by its guard. -/
inductive Run (conn : Int) (buf : Bytes) (k : Nat) : Outcome → Prop where
  | drained {calls rest} (written : Writes conn buf k calls k) :
      Run conn buf k ⟨.drained, k, calls, rest⟩
  | stopped {calls sent n rest} (written : Writes conn buf k calls sent)
      (room : sent < k) (ok : allowed (k - sent) n) (stop : n ≤ 0) :
      Run conn buf k ⟨.stopped, sent, calls ++ [request conn buf k sent n], rest⟩
  | waiting {calls sent} (written : Writes conn buf k calls sent) (room : sent < k) :
      Run conn buf k ⟨.waiting, sent, calls, []⟩

variable {conn : Int} {buf : Bytes} {k sent : Nat} {calls : List Write}
  {replies : List Int} {r : Outcome}

theorem Writes.bound (w : Writes conn buf k calls sent) : sent ≤ k := by
  cases w with
  | start => exact Nat.zero_le _
  | advance _ _ ok _ => obtain ⟨_, _, _⟩ := ok; omega

theorem loop_sound (w : Writes conn buf k calls sent)
    (evaluated : loop conn buf k sent calls replies = some r) :
    Run conn buf k r ∧ r.calls.map Write.returned ++ r.remaining =
      calls.map Write.returned ++ replies := by
  induction replies generalizing sent calls with
  | nil =>
    rw [loop] at evaluated
    split at evaluated
    · obtain rfl := Option.some.inj evaluated
      exact ⟨.waiting w (by assumption), rfl⟩
    · obtain rfl := Option.some.inj evaluated
      have : sent = k := by have := w.bound; omega
      subst sent
      exact ⟨.drained w, rfl⟩
  | cons n tail ih =>
    rw [loop] at evaluated
    split at evaluated
    · rename_i room
      split at evaluated
      · rename_i ok
        dsimp only at evaluated
        split at evaluated
        · rename_i stop
          obtain rfl := Option.some.inj evaluated
          exact ⟨.stopped w room ok stop, by simp [request]⟩
        · obtain ⟨run, steps⟩ := ih (.advance w room ok (by omega)) evaluated
          exact ⟨run, by simpa [request] using steps⟩
      · contradiction
    · obtain rfl := Option.some.inj evaluated
      have : sent = k := by have := w.bound; omega
      subst sent
      exact ⟨.drained w, rfl⟩

theorem Writes.prefix_bytes (w : Writes conn buf k calls sent) :
    (calls.flatMap fun c => Host.transferred c.host) = buf.take sent := by
  induction w with
  | start => simp
  | advance _ _ _ _ ih =>
    rw [List.flatMap_append, ih, List.take_add]
    simp [Host.transferred, Write.host, request]

theorem Writes.progress (w : Writes conn buf k calls sent) :
    calls.length ≤ sent ∧ (sent = 0 → calls = []) ∧
    (0 < sent → 0 < calls.length ∧
      0 < (calls.getLast?.map Write.returned).getD 0 ∧
      (calls.getLast?.map Write.returned).getD 0 ≤ (sent : Int)) := by
  induction w with
  | start => simp
  | advance _ _ _ _ ih =>
    simp only [List.length_append, List.length_cons, List.length_nil, List.getLast?_concat,
      Option.map_some, Option.getD_some, request]
    refine ⟨by omega, fun h => by omega, fun _ => ⟨by omega, by omega, by omega⟩⟩

/-- The public postconditions on returning executions, with acknowledgement
and attempt counts computed independently from the actual call windows. -/
def Post (k : Nat) (r : Outcome) : Prop :=
  r.sent ≤ k ∧ r.acknowledged = r.sent ∧
  (k = 0 → r.attempts = 0 ∧ r.last = 0) ∧
  (0 < k → 0 < r.attempts) ∧
  (r.sent < k → -4095 ≤ r.last ∧ r.last ≤ 0 ∧ r.attempts ≤ r.sent + 1) ∧
  (r.sent = k → 0 < k → 0 < r.last ∧ r.last ≤ (r.sent : Int) ∧ r.attempts ≤ r.sent)

theorem Run.prefix_bytes (run : Run conn buf k r) : r.output = buf.take r.sent := by
  cases run with
  | drained w | waiting w _ => exact w.prefix_bytes
  | stopped w _ _ stop =>
    unfold Outcome.output
    rw [List.flatMap_append, w.prefix_bytes]
    simp [Host.transferred, Write.host, request, Int.toNat_of_nonpos stop]

theorem Run.drained_iff (run : Run conn buf k r) : r.status = .drained ↔ r.sent = k := by
  cases run with
  | drained => simp
  | stopped _ h _ _ | waiting _ h => simp [Nat.ne_of_lt h]

theorem Run.bound (run : Run conn buf k r) : r.sent ≤ k := by
  cases run with
  | drained => exact Nat.le_refl _
  | stopped _ h _ _ | waiting _ h => exact Nat.le_of_lt h

theorem Run.acknowledged (run : Run conn buf k r) (fits : k ≤ buf.length) :
    r.acknowledged = r.sent := by
  rw [Outcome.acknowledged, run.prefix_bytes, List.length_take_of_le (Nat.le_trans run.bound fits)]

theorem Run.post (run : Run conn buf k r) (fits : k ≤ buf.length)
    (returned : r.status ≠ .waiting) : Post k r := by
  refine ⟨run.bound, run.acknowledged fits, ?_⟩
  cases run with
  | waiting => contradiction
  | drained w =>
    obtain ⟨count, empty, positive⟩ := w.progress
    simp only [Outcome.attempts, Outcome.last, Nat.lt_irrefl, false_implies, true_and,
      true_implies]
    exact ⟨fun h => by simp [empty h], fun h => (positive h).1,
      fun h => ⟨(positive h).2.1, (positive h).2.2, count⟩⟩
  | stopped w room ok stop =>
    have count := w.progress.1
    have lower := ok.1
    simp only [Outcome.attempts, Outcome.last, List.getLast?_concat, Option.map_some,
      Option.getD_some, request, List.length_append, List.length_cons, List.length_nil]
    omega

theorem correct (fits : k ≤ buf.length) (evaluated : sendAll conn buf k replies = some r) :
    Run conn buf k r ∧ r.calls.map Write.returned ++ r.remaining = replies ∧
    r.output = buf.take r.sent ∧ (r.status = .drained ↔ r.sent = k) ∧
    (r.status ≠ .waiting → Post k r) := by
  obtain ⟨run, steps⟩ := loop_sound .start evaluated
  exact ⟨run, steps, run.prefix_bytes, run.drained_iff, run.post fits⟩

/-- Conditions only on replies actually used by the loop. An arbitrary
tail after a stopped call or a full drain is immaterial. -/
def Valid (k sent : Nat) : List Int → Prop
  | [] => True
  | n :: tail => sent < k →
      allowed (k - sent) n ∧ (0 < n → Valid k (sent + n.toNat) tail)

theorem loop_iff_valid :
    (∃ r, loop conn buf k sent calls replies = some r) ↔ Valid k sent replies := by
  induction replies generalizing sent calls with
  | nil => simp [loop, Valid]; split <;> simp
  | cons n tail ih =>
    rw [loop, Valid]
    by_cases room : sent < k
    · simp only [room, if_true, true_implies]
      by_cases ok : allowed (k - sent) n
      · by_cases stop : n ≤ 0
        · simp [stop, Int.not_lt.mpr stop]
        · simpa [ok, stop, Int.lt_of_not_ge stop] using
            ih (sent := sent + n.toNat) (calls := calls ++ [request conn buf k sent n])
      · simp [ok]
    · simp [room]

theorem Writes.replies_ok (w : Writes conn buf k calls sent) :
    ((calls.map Write.returned).map Int.toNat).sum = sent ∧
    ∀ c ∈ calls, 0 < c.returned := by
  induction w with
  | start => simp
  | advance _ _ _ positive ih =>
    constructor
    · rw [List.map_append, List.map_append, List.sum_append, ih.1]
      simp [request]
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact ih.2 c hc
      · obtain rfl := List.mem_singleton.mp hc
        exact positive

theorem Run.attempt_bound (run : Run conn buf k r) : r.attempts ≤ k := by
  cases run with
  | drained w => exact w.progress.1
  | stopped w room _ _ =>
    have := w.progress.1
    simp only [Outcome.attempts, List.length_append, List.length_singleton]
    omega
  | waiting w room => exact Nat.le_trans w.progress.1 (Nat.le_of_lt room)

/-- A pending call cannot be reported as a short return. There have been
fewer than k replies, and all of them were positive. -/
theorem waiting (evaluated : sendAll conn buf k replies = some r)
    (pending : r.status = .waiting) :
    replies.length ≤ r.sent ∧ r.sent < k ∧
    (replies.map Int.toNat).sum = r.sent ∧ ∀ n ∈ replies, 0 < n := by
  obtain ⟨run, steps⟩ := loop_sound .start evaluated
  cases run with
  | drained | stopped => contradiction
  | waiting w room =>
    simp only [List.map_nil, List.nil_append, List.append_nil] at steps
    subst replies
    refine ⟨by rw [List.length_map]; exact w.progress.1, room, w.replies_ok.1, ?_⟩
    intro n hn
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
    exact w.replies_ok.2 c hc

/-- A valid schedule of k replies always terminates, possibly with a
short return after a zero or negative response. -/
theorem terminates (conn : Int) (buf : Bytes) (valid : Valid k 0 replies)
    (enough : k ≤ replies.length) :
    ∃ r, sendAll conn buf k replies = some r ∧ r.status ≠ .waiting := by
  obtain ⟨r, run⟩ := (loop_iff_valid (conn := conn) (buf := buf) (calls := [])).mpr valid
  refine ⟨r, run, fun pending => ?_⟩
  obtain ⟨_, _, _⟩ := waiting run pending
  omega

/-- Every positive schedule that supplies enough bytes drains the frame.
This includes all valid sequences of k positive short writes. -/
theorem drains (conn : Int) (buf : Bytes) (valid : Valid k 0 replies)
    (positive : ∀ n ∈ replies, 0 < n)
    (enough : k ≤ replies.length ∨ k ≤ (replies.map Int.toNat).sum) :
    ∃ r, sendAll conn buf k replies = some r ∧ r.status = .drained ∧
      r.sent = k ∧ r.output = buf.take k := by
  obtain ⟨r, evaluated⟩ :=
    (loop_iff_valid (conn := conn) (buf := buf) (calls := [])).mpr valid
  obtain ⟨run, steps⟩ := loop_sound .start evaluated
  refine ⟨r, evaluated, ?_⟩
  have done : r.status = .drained := by
    cases run with
    | drained => rfl
    | @stopped _ _ n _ _ _ _ stop =>
      simp only [List.map_nil, List.nil_append] at steps
      have : 0 < n := positive n (by rw [← steps]; simp [request])
      omega
    | waiting _ _ =>
      obtain ⟨_, _, _, _⟩ := waiting evaluated rfl
      omega
  exact ⟨done, run.drained_iff.mp done, by rw [run.prefix_bytes, run.drained_iff.mp done]⟩

/-- Completed, positive calls only. The final zero or error, if present,
contributes no bytes and must never be replayed as a successful write. -/
def Outcome.successful (r : Outcome) :=
  if r.status = .stopped then r.calls.dropLast else r.calls

theorem Run.written (run : Run conn buf k r) : Writes conn buf k r.successful r.sent := by
  cases run with
  | drained w | waiting w _ => exact w
  | stopped w _ _ _ => simpa [Outcome.successful] using w

theorem shorter {m : Nat} (le : m ≤ k) (buf : Bytes) :
    buf.take m <+: buf.take k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [List.take_add]
  exact List.prefix_append _ _

private theorem next_ready {pending : Bytes} {count : Nat} (fits : k ≤ buf.length)
    (ready : buf.take k <+: complete pending) (ok : sent + count ≤ k) :
    (buf.drop sent).take count <+: complete (pending.drop sent) := by
  have first := (shorter (show sent ≤ k by omega) buf).trans ready
  have cut := drain pending (buf.take sent) [] first
  rw [List.append_nil, List.append_nil, List.length_take_of_le (by omega)] at cut
  obtain ⟨tail, eq⟩ := (shorter ok buf).trans ready
  rw [cut, List.take_add, List.append_assoc] at eq
  exact ⟨tail, List.append_cancel_left eq⟩

/-- Each individual request, including a short write in the middle of a
line, advances the existing Host.step decoder. The positive handle is the
one reported by os_accept. The caller supplies a complete pending prefix. -/
theorem Writes.replay (w : Writes conn buf k calls sent) (live : 0 < conn)
    (fits : k ≤ buf.length) (s : Host.State) (ready : buf.take k <+: complete s.pending) :
    ∃ t, (calls.map Write.host).foldlM (Host.step conn.toNat) s = some t ∧
      t.input = s.input ∧ t.output = s.output ++ buf.take sent ∧
      t.pending = s.pending.drop sent ∧ t.rounds = s.rounds := by
  induction w with
  | start => exact ⟨s, rfl, rfl, by simp, by simp, rfl⟩
  | @advance calls sent n _ room ok pos ih =>
    obtain ⟨mid, prior, input, output, pending, rounds⟩ := ih
    let c := (request conn buf k sent n).host
    let chunk := Host.transferred c
    have size := ok.2.2
    have win : Host.window conn.toNat c := by
      exact ⟨by omega, rfl, show 0 < k - sent by omega,
        show sent + (k - sent) ≤ buf.length by omega, by exact Int.le_of_lt pos, size⟩
    have length : chunk.length = n.toNat := by
      simp only [chunk, c, Host.transferred, request, Write.host, List.length_take, List.length_drop]
      omega
    have nonempty : chunk ≠ [] := by
      intro empty
      rw [empty, List.length_nil] at length
      omega
    have send : c.sending = true := rfl
    have front : chunk <+: complete mid.pending := by
      rw [pending]
      exact next_ready fits ready (show sent + n.toNat ≤ k by omega)
    rw [List.map_append, List.foldlM_append, prior]
    simp only [List.map_cons, List.map_nil, Option.bind_some, List.foldlM_cons,
      List.foldlM_nil, bind_pure, Option.bind_eq_bind]
    change ∃ t, Host.step conn.toNat mid c = some t ∧ _
    rw [Host.step, dif_pos ⟨win, nonempty⟩, if_pos send, dif_pos front]
    refine ⟨_, rfl, input, ?_, ?_, rounds⟩
    · dsimp only
      rw [output, List.append_assoc, List.take_add]
      rfl
    · change mid.pending.drop chunk.length = _
      rw [pending, length, List.drop_drop]

/-- Replay all bytes acknowledged by this invocation after any accepted
connection history. This also covers a stalled or aborted frame. -/
theorem replay (run : Run conn buf k r) (live : 0 < conn) (fits : k ≤ buf.length)
    {before : List Host.Call} {s : Host.State} (prior : Host.replay conn.toNat before = some s)
    (ready : buf.take k <+: complete s.pending) :
    ∃ t, Host.replay conn.toNat (before ++ r.successful.map Write.host) = some t ∧
      t.input = s.input ∧ t.output = s.output ++ r.output ∧
      t.pending = s.pending.drop r.sent ∧ t.rounds = s.rounds := by
  obtain ⟨t, steps, input, output, pending, rounds⟩ := run.written.replay live fits s ready
  refine ⟨t, ?_, input, by rw [run.prefix_bytes, output], pending, rounds⟩
  unfold Host.replay at prior ⊢
  rw [List.foldlM_append, prior]
  exact steps

/-- Including a failed or zero-length send as a positive host event always
fails replay, even if all prior events were accepted. -/
theorem stopped_rejected (run : Run conn buf k r) (stopped : r.status = .stopped)
    (before : List Host.Call) :
    Host.replay conn.toNat (before ++ r.calls.map Write.host) = none := by
  cases run with
  | waiting | drained => contradiction
  | @stopped calls sent n rest _ _ _ stop =>
    unfold Host.replay
    rw [List.map_append, ← List.append_assoc, List.foldlM_append]
    cases (before ++ calls.map Write.host).foldlM (Host.step conn.toNat) Host.start with
    | none => rfl
    | some s =>
      simp [Host.step, Host.transferred, Write.host, request, Int.toNat_of_nonpos stop]

/-- An unfinished response stream cannot certify having delivered all complete
lines. Even draining one frame is enough only when it covers all of them. -/
theorem exact_iff (run : Run conn buf k r) (fits : k ≤ buf.length)
    (s : Host.State) (ready : buf.take k <+: complete s.pending) :
    s.output ++ r.output = complete s.input ↔
      r.status = .drained ∧ buf.take k = complete s.pending := by
  have cut := ordered s.valid []
  simp only [List.append_nil] at cut
  rw [cut, run.prefix_bytes, run.drained_iff]
  constructor
  · intro delivered
    have eq := List.append_cancel_left delivered
    have lengths := congrArg List.length eq
    have bound := ready.length_le
    rw [List.length_take_of_le fits] at bound
    rw [List.length_take_of_le (Nat.le_trans run.bound fits)] at lengths
    have result : r.sent = k := by have := run.bound; omega
    exact ⟨result, result ▸ eq⟩
  · rintro ⟨eq, all⟩
    rw [eq, all]

theorem keep_line (front tail : Bytes) :
    complete (front ++ LF :: tail) = front ++ LF :: complete tail := by
  induction front with
  | nil => simp [complete]
  | cons b bs ih =>
    have hasLF : LF ∈ b :: (bs ++ LF :: tail) := by simp
    rw [List.cons_append, complete, if_pos hasLF, ih, List.cons_append]

/-- The successful branch of lines::frame supplies the LF at k - 1.
A later line in the same receive window is allowed. -/
theorem frame_ready {used : Nat} (positive : 0 < k) (fits : k ≤ used)
    (lf : buf[k - 1]? = some LF) :
    buf.take k <+: complete (buf.take used) := by
  have line : buf.take k = buf.take (k - 1) ++ [LF] := by
    have eq := List.take_add_one (i := k - 1) (l := buf)
    rwa [lf, Nat.sub_add_cancel positive] at eq
  obtain ⟨tail, split⟩ := shorter fits buf
  rw [line, List.append_assoc, List.singleton_append] at split
  rw [← split, keep_line, line]
  exact ⟨complete tail, by simp⟩

/-- Replay on the caller's live buffer. The decoder's remaining pending
bytes are exactly the window that shift retains after a successful drain. -/
theorem replay_frame (run : Run conn buf k r) (live : 0 < conn)
    {before : List Host.Call} {s : Host.State} (prior : Host.replay conn.toNat before = some s)
    {used : Nat} (buffer : s.pending = buf.take used) (size : used ≤ buf.length)
    (positive : 0 < k) (fits : k ≤ used) (lf : buf[k - 1]? = some LF) :
    ∃ t, Host.replay conn.toNat (before ++ r.successful.map Write.host) = some t ∧
      t.input = s.input ∧ t.output = s.output ++ buf.take r.sent ∧
      t.pending = (buf.drop r.sent).take (used - r.sent) ∧ t.rounds = s.rounds := by
  have ready : buf.take k <+: complete s.pending := by
    rw [buffer]
    exact frame_ready positive fits lf
  obtain ⟨t, ok, input, output, pending, rounds⟩ :=
    replay run live (Nat.le_trans fits size) prior ready
  rw [buffer, List.drop_take] at pending
  rw [run.prefix_bytes] at output
  exact ⟨t, ok, input, output, pending, rounds⟩

/- A nonzero offset, extra buffer bytes and unused replies are intentional. -/
example : sendAll 7 [65, 66, LF, 90] 3 [1, 2, -1] =
    some ⟨.drained, 3, [request 7 [65, 66, LF, 90] 3 0 1,
      request 7 [65, 66, LF, 90] 3 1 2], [-1]⟩ := by decide

example : (sendAll 7 [65, LF] 2 [1]).map Outcome.status = some .waiting := by decide
example : (sendAll 7 [65, LF] 2 [1, 0, 1]).map Outcome.status = some .stopped := by decide
example : (sendAll 7 [65, LF] 2 [1, -4095]).map Outcome.output = some [65] := by decide
example : sendAll 7 [65, LF] 2 [1, 2] = none := by decide
example : sendAll 7 [65, LF] 2 [-4096] = none := by decide
example : sendAll 0 [] 0 [1] = some ⟨.drained, 0, [], [1]⟩ := by decide

end NativeProof.EchoTrace.Delivery
