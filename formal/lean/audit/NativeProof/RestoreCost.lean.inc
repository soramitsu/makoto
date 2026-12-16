import HistoryRun

/-!
Restore clones the key and may then copy a value. Pass the one-based
failure index through each phase, keeping zero for a fault-free run.
-/
namespace NativeProof.RestoreCost
open GetAllocation HistoryTable HistoryRun

def paid (c : Cost) (f : Nat) : Bool :=
  c.ok && !decide (0 < f ∧ f ≤ c.calls.length)

def asked (c : Cost) (f : Nat) : List Nat :=
  if 0 < f then c.calls.take f else c.calls

def «prefix» (t : TableState) (c : Cost) (f : Nat) (next : Nat → Option TableRun) :
    Option TableRun :=
  if paid c f then
    (next (f - c.calls.length)).map (fun r => { r with calls := c.calls ++ r.calls })
  else some ⟨t, .error (), asked c f⟩

-- A failure at the first request after preparation belongs to the table.
theorem preparePrefix (t : TableState) (k : Bytes) (v : Option Bytes)
    (c : Cost) (f : Nat) :
    prepare t k v c f = «prefix» t c f (fun n => update t k v (decide (n = 1))) := by
  by_cases denied : 0 < f ∧ f ≤ c.calls.length
  · simp [prepare, «prefix», paid, asked, denied]
  have all : asked c f = c.calls := by
    unfold asked
    split
    · exact List.take_of_length_le (by omega)
    · rfl
  have last : f - c.calls.length = 1 ↔ f = c.calls.length + 1 := by omega
  simp only [prepare, «prefix», paid, if_neg denied, decide_eq_false denied, all, last]
  cases c.ok
  · rfl
  · cases update t k v (decide (f = c.calls.length + 1)) <;> rfl

-- The first phase can exhaust its capacity even when no allocation
-- is denied. In that case there are no calls from the second phase.
theorem askedCharge (a b : Cost) (f : Nat) :
    asked (charge a b) f =
      if paid a f then a.calls ++ asked b (f - a.calls.length) else asked a f := by
  by_cases ok : a.ok = true
  · by_cases pos : 0 < f
    · by_cases early : f ≤ a.calls.length
      · simp [charge, ok, asked, paid, pos, early, List.take_append_of_le_length early]
      · have later : 0 < f - a.calls.length := by omega
        simp [charge, ok, asked, paid, pos, early, later, List.take_append,
          List.take_of_length_le (Nat.le_of_not_ge early)]
    · simp [show f = 0 by omega, charge, ok, asked, paid]
  · simp [charge, paid, ok]

theorem paidCharge (a b : Cost) (f : Nat) :
    paid (charge a b) f = (paid a f && paid b (f - a.calls.length)) := by
  cases ok : a.ok with
  | false => simp [charge, paid, ok]
  | true =>
    apply Bool.eq_iff_iff.mpr
    cases second : b.ok <;> simp [charge, paid, ok, second]
    omega

theorem splitBill (t : TableState) (k : Bytes) (v : Option Bytes) (a b : Cost) (f : Nat) :
    prepare t k v (charge a b) f =
      «prefix» t a f (fun n => «prefix» t b n (fun m => update t k v (decide (m = 1)))) := by
  rw [preparePrefix]
  simp only [«prefix», paidCharge, askedCharge]
  cases first : paid a f with
  | false => rfl
  | true =>
    have ok : a.ok = true := (Bool.and_eq_true_iff.mp first).1
    cases paid b (f - a.calls.length) with
    | false => rfl
    | true =>
      simp [charge, ok, Nat.sub_sub, List.append_assoc, Function.comp_def]

run_cmd do
  checkNativeProofAxioms ``preparePrefix
  checkNativeProofAxioms ``askedCharge
  checkNativeProofAxioms ``paidCharge
  checkNativeProofAxioms ``splitBill

end NativeProof.RestoreCost
