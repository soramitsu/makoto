import Std

/-! One connection of the echo trace oracle. Events carry exactly the bytes
successfully transferred. This model makes no assumptions about host progress. -/

namespace NativeProof.EchoTrace

abbrev Bytes := List UInt8
abbrev LF : UInt8 := 10

/-- Keep each byte precisely when its remaining suffix contains an LF.
This includes the last LF and discards the unfinished final line. -/
def complete : Bytes → Bytes
  | [] => []
  | b :: bs => if LF ∈ b :: bs then b :: complete bs else []

theorem unfinished (bs : Bytes) (h : LF ∉ bs) : complete bs = [] := by
  cases bs with
  | nil => rfl
  | cons => rw [complete, if_neg h]

/-- Agreement with cutting immediately after the last LF. -/
theorem through_last (front tail : Bytes) (h : LF ∉ tail) :
    complete (front ++ LF :: tail) = front ++ [LF] := by
  induction front with
  | nil => simp [complete, unfinished tail h]
  | cons b bs ih =>
    have ready : LF ∈ b :: (bs ++ LF :: tail) := by simp
    rw [List.cons_append, complete, if_pos ready, ih, List.cons_append]

/-- A legal short write removes the same prefix even if more bytes arrive
later. The prefix can split a line or cross several line boundaries. -/
theorem drain (pending chunk more : Bytes) (ok : chunk <+: complete pending) :
    complete (pending ++ more) = chunk ++ complete (pending.drop chunk.length ++ more) := by
  induction chunk generalizing pending with
  | nil => simp
  | cons b bs ih =>
    cases pending with
    | nil => simp [complete] at ok
    | cons x xs =>
      by_cases lf : LF ∈ x :: xs
      · rw [complete, if_pos lf, List.cons_prefix_cons] at ok
        have ready : LF ∈ x :: (xs ++ more) := List.mem_append_left more lf
        rw [List.cons_append, complete, if_pos ready, List.length_cons, List.drop_succ_cons,
          List.cons_append, ok.1, ih xs ok.2]
      · simp [complete, lf] at ok

/-- Indices are received bytes, sent bytes, pending buffer and successful
read count. Read and write chunk sizes are independent. -/
inductive Trace : Bytes → Bytes → Bytes → Nat → Prop where
  | start : Trace [] [] [] 0
  | receive {input output pending n chunk} (prior : Trace input output pending n)
      (drained : LF ∉ pending) (limit : n < 1000000) (nonempty : chunk ≠ [])
      (fits : chunk.length ≤ 4096 - pending.length) :
      Trace (input ++ chunk) output (pending ++ chunk) (n + 1)
  | sent {input output pending n chunk} (prior : Trace input output pending n)
      (nonempty : chunk ≠ []) (ready : chunk <+: complete pending) :
      Trace input (output ++ chunk) (pending.drop chunk.length) n

variable {input output pending : Bytes} {n : Nat}

/-- Quantifying over future input makes the receive step independent of
how the next line is segmented. -/
theorem ordered (trace : Trace input output pending n) (more : Bytes) :
    complete (input ++ more) = output ++ complete (pending ++ more) := by
  induction trace generalizing more with
  | start => rfl
  | receive _ _ _ _ _ ih => rw [List.append_assoc, List.append_assoc, ih]
  | sent _ _ ready ih => rw [ih, drain _ _ more ready, List.append_assoc]

theorem sent_prefix (trace : Trace input output pending n) : output <+: complete input := by
  have h := ordered trace []
  simp only [List.append_nil] at h
  rw [h]
  exact List.prefix_append _ _

def cleanEOF (pending : Bytes) (n : Nat) : Prop :=
  LF ∉ pending ∧ pending.length < 4096 ∧ n < 1000000

theorem exact_echo (trace : Trace input output pending n) (closed : cleanEOF pending n) :
    output = complete input := by
  simpa only [List.append_nil, unfinished pending closed.1] using (ordered trace []).symm

theorem segmentation {output' pending' : Bytes} {m : Nat}
    (first : Trace input output pending n) (eof : cleanEOF pending n)
    (second : Trace input output' pending' m) (eof' : cleanEOF pending' m) :
    output = output' :=
  (exact_echo first eof).trans (exact_echo second eof').symm

/-- Swapping two complete lines preserves the byte count. Even an unfinished
trace with that output would violate the ordered-prefix invariant. -/
theorem counts_miss_reordering :
    ([98, LF, 97, LF] : Bytes).length = (complete [97, LF, 98, LF]).length ∧
    ¬ Trace [97, LF, 98, LF] [98, LF, 97, LF] pending n := by
  refine ⟨by decide, fun trace => ?_⟩
  exact (by decide : ¬ ([98, LF, 97, LF] : Bytes) <+: complete [97, LF, 98, LF]) (sent_prefix trace)

end NativeProof.EchoTrace
