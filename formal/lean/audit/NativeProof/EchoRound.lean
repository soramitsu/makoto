import audit.NativeProof.EchoDelivery

/-! One inner loop of serve_connection after a receive. The active prefix
is buf[0..used). Keep the physical buffer too, since send_all borrows the
entire slice, including stale bytes after the active prefix. -/
namespace NativeProof.EchoTrace.Delivery.Round

inductive Exit where
  | readMore | tooLong | stopped | waiting
  deriving DecidableEq

structure Result where
  exit : Exit
  active : Bytes
  calls : List Write
  remaining : List Int

def Result.output (r : Result) := r.calls.flatMap fun c => Host.transferred c.host

def Result.finished (r : Result) : Prop := r.exit = .readMore ∨ r.exit = .tooLong

/-- shift copies the suffix to the front and does not clear unused bytes. -/
def shift (buf rest : Bytes) := rest ++ buf.drop rest.length

/-- The first LF splits the current window uniquely. At a full buffer a
line ending exactly at capacity still takes the send branch. A stopped
write or unanswered request prevents any shift or further sends. -/
inductive Handle (conn : Int) : Bytes → Bytes → List Int → Result → Prop where
  | endOfLines {buf active replies} (absent : LF ∉ active) :
      Handle conn buf active replies
        ⟨if active.length = 4096 then .tooLong else .readMore, active, [], replies⟩
  | halt {buf front rest replies r} (first : LF ∉ front)
      (sent : sendAll conn buf (front.length + 1) replies = some r)
      (short : r.status ≠ .drained) :
      Handle conn buf (front ++ LF :: rest) replies
        ⟨if r.status = .waiting then .waiting else .stopped,
          front ++ LF :: rest, r.calls, r.remaining⟩
  | next {buf front rest replies r t} (first : LF ∉ front)
      (sent : sendAll conn buf (front.length + 1) replies = some r)
      (full : r.status = .drained)
      (tail : Handle conn (shift buf rest) rest r.remaining t) :
      Handle conn buf (front ++ LF :: rest) replies {t with calls := r.calls ++ t.calls}

variable {conn : Int} {buf active front rest : Bytes} {replies : List Int} {t : Result}

private theorem head_window (fits : front ++ LF :: rest <+: buf) :
    front.length + 1 ≤ buf.length ∧ buf.take (front.length + 1) = front ++ [LF] := by
  have line : front ++ [LF] <+: buf :=
    List.IsPrefix.trans ⟨rest, by simp⟩ fits
  exact ⟨by simpa using line.length_le, by simpa using (List.prefix_iff_eq_take.mp line).symm⟩

/-- The handler consumes exactly the recorded replies in order. -/
theorem schedule (h : Handle conn buf active replies t) :
    t.calls.map Write.returned ++ t.remaining = replies := by
  induction h with
  | endOfLines => rfl
  | halt _ sent _ =>
    obtain ⟨_, steps⟩ := loop_sound .start sent
    exact steps
  | next _ sent _ _ ih =>
    obtain ⟨_, steps⟩ := loop_sound .start sent
    rw [List.map_append, List.append_assoc, ih]
    exact steps

/-- Every attempt is in frame order. Returning to receive or discovering
a full unterminated buffer delivers exactly the complete lines and retains
the unfinished tail. A stopped or stalled send delivers a strict prefix. -/
theorem ordered (h : Handle conn buf active replies t) (fits : active <+: buf) :
    t.output <+: complete active ∧
    (t.output = complete active ↔ t.finished) ∧
    (t.finished → active = t.output ++ t.active ∧ LF ∉ t.active) := by
  induction h with
  | endOfLines absent =>
    rw [unfinished _ absent]
    simp [Result.output, Result.finished, absent]
    omega
  | @halt buf front rest replies r _ sent short =>
    obtain ⟨size, line⟩ := head_window fits
    obtain ⟨run, _, output, drained, _⟩ := correct size sent
    have lt : r.sent < front.length + 1 := by
      have := run.bound
      have := mt drained.mpr short
      omega
    have prefixLine := shorter (Nat.le_of_lt lt) buf
    rw [line, ← output] at prefixLine
    have prefixAll : r.output <+: complete (front ++ LF :: rest) := by
      rw [keep_line]
      exact prefixLine.trans ⟨complete rest, by simp⟩
    have neq : r.output ≠ complete (front ++ LF :: rest) := by
      intro eq
      have len := run.acknowledged size
      rw [Outcome.acknowledged, eq, keep_line, List.length_append, List.length_cons] at len
      omega
    refine ⟨prefixAll, ?_, ?_⟩
    · change r.output = _ ↔ _
      simp [neq, Result.finished]
      split <;> simp
    · unfold Result.finished
      split <;> simp
  | @next buf front rest replies r t _ sent full _ ih =>
    obtain ⟨size, line⟩ := head_window fits
    obtain ⟨_, _, output, drained, _⟩ := correct size sent
    rw [drained.mp full, line] at output
    obtain ⟨prefixTail, exactTail, remainder⟩ := ih (List.prefix_append _ _)
    have joined :
        Result.output {t with calls := r.calls ++ t.calls} = (front ++ [LF]) ++ t.output := by
      rw [Result.output, List.flatMap_append, ← output]
      rfl
    rw [joined, keep_line]
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨more, eq⟩ := prefixTail
      exact ⟨more, by simp [eq]⟩
    · change _ ↔ t.finished
      simpa using exactTail
    · intro done
      obtain ⟨eq, absent⟩ := remainder done
      exact ⟨by simp [eq], absent⟩

/- Two complete lines and a trailing fragment. The second schedule stops
after one byte of the second line, so the following reply stays unused. -/
example : ∃ t, Handle 7 [65, LF, 66, LF, 67] [65, LF, 66, LF, 67] [1, 1, 2] t ∧
    t.output = [65, LF, 66, LF] ∧ t.active = [67] ∧ t.exit = .readMore := by
  refine ⟨_, .next (front := [65]) (rest := [66, LF, 67]) (by decide) rfl rfl
    (.next (front := [66]) (rest := [67]) (by decide) rfl rfl (.endOfLines (by decide))), ?_⟩
  decide

example : ∃ t, Handle 7 [65, LF, 66, LF, 67] [65, LF, 66, LF, 67] [2, 1, 0, 1] t ∧
    t.output = [65, LF, 66] ∧ t.remaining = [1] ∧ t.exit = .stopped := by
  refine ⟨_, .next (front := [65]) (rest := [66, LF, 67]) (by decide) rfl rfl
    (.halt (front := [66]) (rest := [67]) (by decide) rfl (by decide)), ?_⟩
  decide

end NativeProof.EchoTrace.Delivery.Round

namespace NativeProof.EchoTrace.Delivery.Connection

inductive Status where
  | reading | eof | readError (code : Int) | roundLimit | tooLong | stopped | waiting
  deriving DecidableEq

def Status.delivered (s : Status) : Prop := s ≠ .stopped ∧ s ≠ .waiting

def afterRound (exit : Round.Exit) (n : Nat) : Status :=
  match exit with
  | .readMore => if n < 1000000 then .reading else .roundLimit
  | .tooLong => .tooLong
  | .stopped => .stopped
  | .waiting => .waiting

/-- A finite history from accept, indexed by received bytes, acknowledged
bytes, active buffer, positive read count, unused replies and status.
Only reading admits another receive. The unused part of each physical
receive buffer is arbitrary, including any stale bytes from earlier rounds. -/
inductive History (conn : Int) (writes : List Int) :
    Bytes → Bytes → Bytes → Nat → List Int → Status → Prop where
  | start : History conn writes [] [] [] 0 writes .reading
  | receive {i o p n replies bytes buf t}
      (prior : History conn writes i o p n replies .reading)
      (limit : n < 1000000) (nonempty : bytes ≠ []) (fits : bytes.length ≤ 4096 - p.length)
      (capacity : buf.length = 4096) (window : p ++ bytes <+: buf)
      (handler : Round.Handle conn buf (p ++ bytes) replies t) :
      History conn writes (i ++ bytes) (o ++ t.output) t.active (n + 1) t.remaining
        (afterRound t.exit (n + 1))
  | close {i o p n replies code} (prior : History conn writes i o p n replies .reading)
      (limit : n < 1000000) (room : p.length < 4096)
      (response : -4095 ≤ code ∧ code ≤ 0) :
      History conn writes i o p n replies (if code = 0 then .eof else .readError code)

variable {conn : Int} {writes replies : List Int} {i o p : Bytes} {n : Nat} {s : Status}

private theorem finished (t : Round.Result) (count : Nat) :
    (afterRound t.exit count).delivered ↔ t.finished := by
  unfold Round.Result.finished
  cases t.exit <;> simp [afterRound, Status.delivered]
  split <;> simp

/-- Every finite observation is ordered. A read failure, EOF, local round
limit or full unterminated line cannot hide a dropped complete frame.
A failed or unanswered write leaves a strict prefix instead. -/
theorem ordered (h : History conn writes i o p n replies s) :
    o <+: complete i ∧ (o = complete i ↔ s.delivered) ∧
    (s.delivered → Trace i o p n ∧ LF ∉ p) := by
  induction h with
  | start => exact ⟨List.prefix_rfl, by simp [complete, Status.delivered], fun _ => ⟨.start, by simp⟩⟩
  | close _ _ _ _ ih =>
    split <;> simpa [Status.delivered] using ih
  | @receive i o p n replies bytes buf t _ limit nonempty fits _ window handler ih =>
    obtain ⟨trace, clear⟩ := ih.2.2 (by simp [Status.delivered])
    obtain ⟨front, exactBytes, tail⟩ := Round.ordered handler window
    rw [EchoTrace.ordered trace bytes, finished]
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨rest, eq⟩ := front
      exact ⟨rest, by simp [eq]⟩
    · simpa using exactBytes
    · intro done
      obtain ⟨split, absent⟩ := tail done
      have read := Trace.receive trace clear limit nonempty fits
      have sent : Trace (i ++ bytes) (o ++ t.output)
          ((p ++ bytes).drop t.output.length) (n + 1) := by
        by_cases empty : t.output = []
        · simpa [empty] using read
        · exact .sent read empty front
      rw [split, List.drop_left] at sent
      exact ⟨sent, absent⟩

/-- Read segmentation and the sizes of individual successful writes do
not affect the bytes seen on any two histories with all lines drained. -/
theorem segmentation {other : Int} {schedule rest : List Int} {out pending : Bytes}
    {count : Nat} {status : Status}
    (a : History conn writes i o p n replies s) (ha : s.delivered)
    (b : History other schedule i out pending count rest status) (hb : status.delivered) :
    o = out := (ordered a).2.1.mpr ha |>.trans ((ordered b).2.1.mpr hb).symm

private theorem complete_prefix (xs : Bytes) : complete xs <+: xs := by
  induction xs with
  | nil => exact List.prefix_rfl
  | cons b rest ih =>
    rw [complete]
    split
    · exact List.cons_prefix_cons.mpr ⟨rfl, ih⟩
    · simp

/-- Cumulative counts on the connection, including any final short write. -/
theorem byte_bound (h : History conn writes i o p n replies s) : o.length ≤ i.length :=
  ((ordered h).1.trans (complete_prefix i)).length_le

/- One line spans two reads. The second round consumes two write replies
and EOF or a read error leaves the same bytes delivered. -/
example : History 7 [1, 1] [65, LF] [65, LF] [] 2 [] .eof ∧
    History 7 [1, 1] [65, LF] [65, LF] [] 2 [] (.readError (-5)) := by
  have first : History 7 [1, 1] [65] [] [65] 1 [1, 1] .reading :=
    .receive (bytes := [65]) (buf := [65] ++ List.replicate 4095 0) .start
      (by decide) (by decide) (by decide) (by rw [List.length_append, List.length_replicate]; decide)
      (List.prefix_append _ _)
      (.endOfLines (by decide))
  have second : History 7 [1, 1] [65, LF] [65, LF] [] 2 [] .reading :=
    .receive (bytes := [LF]) (buf := [65, LF] ++ List.replicate 4094 0) first
      (by decide) (by decide) (by decide) (by rw [List.length_append, List.length_replicate]; decide)
      (List.prefix_append _ _)
      (.next (front := [65]) (rest := []) (by decide) rfl rfl (.endOfLines (by decide)))
  exact ⟨.close (code := 0) second (by decide) (by decide) (by decide),
    by simpa using History.close (code := -5) second (by decide) (by decide) (by decide)⟩

end NativeProof.EchoTrace.Delivery.Connection
