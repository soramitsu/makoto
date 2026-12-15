import RestoreCost

/-!
Restore copies a saved value one byte at a time. A failed push stops
the loop. Its error carries the issued requests and discards the vector.
-/
namespace NativeProof.RestoreCopy
open GetAllocation HistoryRun RestoreCost

structure Buffer where
  bytes : Bytes
  cap : Nat
  calls : List Nat

def push (f : Nat) (s : Buffer) (x : Int) : Except (List Nat) Buffer :=
  match WideReserve.interpPlan s.bytes.length s.cap 1 1 with
  | .fits => .ok { s with bytes := s.bytes ++ [x] }
  | .refuse => .error s.calls
  | .request n =>
    let calls := s.calls ++ [n]
    if f = s.calls.length + 1 then .error calls
    else .ok ⟨s.bytes ++ [x], n, calls⟩

def copy (v : Bytes) (f : Nat) : Option Bytes × List Nat :=
  match v.foldlM (push f) ⟨[], 0, []⟩ with
  | .ok s => (some s.bytes, s.calls)
  | .error calls => (none, calls)

-- The induction invariant tracks capacity as well as the bytes in the
-- successful prefix. Only this specification uses the predicted cost.
private def predicted (v : Bytes) (f : Nat) : Except (List Nat) Buffer :=
  let (cap, c) := pushBytes v.length
  if paid c f then .ok ⟨v, cap, c.calls⟩ else .error (asked c f)

private theorem complete (c : Cost) (f : Nat) (pass : ¬ (0 < f ∧ f ≤ c.calls.length)) :
    asked c f = c.calls := by
  unfold asked
  split
  · exact List.take_of_length_le (by omega)
  · rfl

private theorem advance (v : Bytes) (f : Nat) (x : Int) :
    (predicted v f >>= fun s => push f s x) = predicted (v ++ [x]) f := by
  unfold predicted
  simp only [List.length_append, List.length_singleton, pushBytes]
  generalize pushBytes v.length = bill
  obtain ⟨cap, ok, calls⟩ := bill
  cases ok with
  | false => simp [paid, Bind.bind, Except.bind]
  | true =>
    by_cases denied : 0 < f ∧ f ≤ calls.length
    · cases plan : WideReserve.interpPlan v.length cap 1 1 <;>
        simp [paid, Bind.bind, Except.bind, asked, denied.1, denied.2,
          List.take_append_of_le_length denied.2, show f ≤ calls.length + 1 by omega]
    · simp only [paid, decide_eq_false denied, Bool.not_false, Bool.and_self, if_true,
        Bind.bind, Except.bind, push]
      cases plan : WideReserve.interpPlan v.length cap 1 1 with
      | fits => simp only [decide_eq_false denied, Bool.not_false, Bool.and_self, if_true]
      | refuse => simp [complete ⟨false, calls⟩ f denied]
      | request n =>
        by_cases here : f = calls.length + 1
        · have all : (calls ++ [n]).take (calls.length + 1) = calls ++ [n] :=
            List.take_of_length_le (by simp)
          simp [here, asked, all]
        · have pass : ¬ (0 < f ∧ f ≤ calls.length + 1) := by omega
          simp [here, pass]

private theorem loop (v : Bytes) (f : Nat) :
    v.foldlM (push f) ⟨[], 0, []⟩ = predicted v f := by
  -- Induct by appending one final byte, in the same order as pushBytes.
  rw [← List.reverse_reverse v]
  induction v.reverse with
  | nil =>
    cases f <;> rfl
  | cons x xs ih =>
    rw [List.reverse_cons, List.foldlM_append, ih]
    simpa using advance xs.reverse f x

theorem copied (v : Bytes) (f : Nat) :
    copy v f = ((if paid (pushBytes v.length).2 f then some v else none),
      asked (pushBytes v.length).2 f) := by
  rw [copy, loop, predicted]
  generalize pushBytes v.length = bill
  obtain ⟨cap, c⟩ := bill
  by_cases ok : paid c f = true
  · have pass : ¬ (0 < f ∧ f ≤ c.calls.length) := by
      intro denied
      simp [paid, denied.1, denied.2] at ok
    simp [ok, complete c f pass]
  · simp [ok]

-- The first byte fits after one allocation. Failure at the next request
-- must discard it and prevent a third request.
theorem failedSecond :
    copy [7, 8, 9] 0 = (some [7, 8, 9], [1, 2, 4]) ∧
    copy [7, 8, 9] 2 = (none, [1, 2]) := by decide

run_cmd do
  checkNativeProofAxioms ``copied
  checkNativeProofAxioms ``failedSecond

end NativeProof.RestoreCopy
