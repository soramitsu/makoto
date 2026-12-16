import HistoryRun

/-!
The allocator sees a prefix of a request list computed independently
of the injected failure index. Reaching the byte ceiling or exhausting
the history can also force an error when all requests are granted.
-/
namespace NativeProof.HistoryFailure
open GetAllocation SearchRead HistoryTable HistoryRun
open WideReserve (slots)
open ByteReserve (limit)

-- An extra entry requires growth only on a miss with no spare slot.
def growth (len cap : Nat) (need : Bool) : Cost :=
  if need then
    if len < cap then ⟨true, []⟩
    else if len < slots 48 then
      let next := if cap ≤ slots 48 / 2 ∧ cap * 2 > len + 1 then cap * 2 else len + 1
      ⟨true, [next * 48]⟩
    else ⟨false, []⟩
  else ⟨true, []⟩

def extra (t : TableState) (k : Bytes) (v : Option Bytes) : Cost :=
  growth (t.buckets (bucket k)).length (t.capacity (bucket k)) (needsSlot (contents t k) v)

def forecast (s : State) : Command → Cost
  | .edit k data =>
    if depth s.stack ≥ 2 ^ 64 then ⟨false, []⟩
    else charge (fees false k data (contents s.table k)) (extra s.table k data)
  | .undo =>
    match s.stack with
    | [] => ⟨true, []⟩
    | n :: _ => charge (fees true n.key n.previous none) (extra s.table n.key n.previous)

def Denied (p : Cost) (fault : Nat) : Prop := 0 < fault ∧ fault ≤ p.calls.length

def issued (p : Cost) (fault : Nat) : List Nat :=
  if fault = 0 then p.calls else p.calls.take fault

def Exact (p : Cost) (fault : Nat) (calls : List Nat) (failed : Prop) : Prop :=
  calls = issued p fault ∧ (failed ↔ p.ok = false ∨ Denied p fault)

theorem growth_exact (len cap : Nat) (need deny : Bool) (room : len ≤ cap) (budget : cap ≤ slots 48) :
    let actual := space len cap need deny
    let p := growth len cap need
    actual.calls = p.calls ∧ p.calls.length ≤ 1 ∧
    (actual.ok = false ↔ p.ok = false ∨ (deny = true ∧ p.calls ≠ [])) ∧
    (p.ok = true ↔ (need = true → len < slots 48)) := by
  have fits : len + 1 < 2 ^ 64 := by
    have : slots 48 < 2 ^ 64 - 1 := by decide
    omega
  cases need with
  | false => simp [space, growth]
  | true =>
    simp only [space, growth, if_true, WideReserve.interpPlan, ByteReserve.checkedAdd, if_pos fits]
    have r : len + 1 ≤ cap ↔ len < cap := Iff.rfl
    have f : len + 1 ≤ slots 48 ↔ len < slots 48 := Iff.rfl
    simp only [r, f]
    by_cases ready : len < cap
    · have small : len < slots 48 := by omega
      simp [ready, small]
    · by_cases fits' : len < slots 48 <;> simp [ready, fits']

private theorem update_exact (t : TableState) (k : Bytes) (v : Option Bytes) (deny : Bool)
    (good : Sound t) (key : keyOK k) :
    let p := extra t k v
    ∃ r, update t k v deny = some r ∧ r.calls = p.calls ∧
      (r.reply = .error () ↔ p.ok = false ∨ (deny = true ∧ p.calls ≠ [])) := by
  let need := needsSlot (contents t k) v
  let act := space (t.buckets (bucket k)).length (t.capacity (bucket k)) need deny
  obtain ⟨_, _, failed, _⟩ :=
    space_sound _ _ need deny (good.room (bucket k)) (good.budget (bucket k))
  obtain ⟨calls, _, status, _⟩ :=
    growth_exact _ _ need deny (good.room (bucket k)) (good.budget (bucket k))
  have fits := searchable good key
  simp only [update, TableUpdates.read_view _ _ good.placed fits, Option.bind_eq_bind,
    Option.bind_some, TableUpdates.write_result _ _ _ _ good.placed fits]
  change ∃ r, (do
    let (next, reply) ← some (if TableUpdates.refused (contents t k) v act.ok then
      (t.buckets, Except.error ()) else (TableUpdates.updated t.buckets k v, Except.ok (contents t k)))
    pure (TableRun.mk (setCap t k act.cap next) reply act.calls)) = some r ∧
      r.calls = (extra t k v).calls ∧
      (r.reply = .error () ↔ (extra t k v).ok = false ∨ (deny = true ∧ (extra t k v).calls ≠ []))
  have refused : TableUpdates.refused (contents t k) v act.ok = true ↔ act.ok = false := by
    change (need && !act.ok) = true ↔ act.ok = false
    cases h : act.ok with
    | true => simp
    | false => simp [(failed h).2]
  split
  · rename_i h
    exact ⟨_, rfl, calls, fun _ => status.mp (refused.mp h), fun _ => rfl⟩
  · rename_i h
    refine ⟨_, rfl, calls, ?_⟩
    exact ⟨fun eq => by contradiction, fun denied => False.elim (h (refused.mpr (status.mpr denied)))⟩

private theorem final_request (bill p : Cost) (fault : Nat) (paid : bill.ok = true)
    (passed : ¬ (0 < fault ∧ fault ≤ bill.calls.length)) (last : p.calls.length ≤ 1) :
    issued (charge bill p) fault = bill.calls ++ p.calls ∧
    ((charge bill p).ok = false ∨ Denied (charge bill p) fault ↔
      p.ok = false ∨ (fault = bill.calls.length + 1 ∧ p.calls ≠ [])) := by
  simp only [issued, charge, paid, if_true, Denied, List.length_append]
  constructor
  · split
    · rfl
    · apply List.take_of_length_le
      rw [List.length_append]
      omega
  · apply or_congr Iff.rfl
    rw [ne_eq, ← List.length_eq_zero_iff]
    omega

theorem prepare_exact (t : TableState) (k : Bytes) (v : Option Bytes) (bill : Cost) (fault : Nat)
    (good : Sound t) (key : keyOK k) :
    ∃ r, prepare t k v bill fault = some r ∧
      Exact (charge bill (extra t k v)) fault r.calls (r.reply = .error ()) := by
  unfold prepare
  split
  · rename_i h
    obtain ⟨low, high⟩ := h
    refine ⟨_, rfl, ?_, ?_⟩
    · cases ok : bill.ok <;> simp [issued, charge, ok, Nat.ne_of_gt low, List.take_append_of_le_length high]
    · cases ok : bill.ok <;> simp [charge, ok, Denied, low] <;> omega
  · rename_i passed
    split
    · rename_i bad
      have failed : bill.ok = false := by simpa using bad
      refine ⟨_, rfl, ?_, ?_⟩
      · simp only [issued, charge, failed, Bool.false_eq_true, if_false]
        split
        · rfl
        · exact (List.take_of_length_le (by omega)).symm
      · simp [charge, failed]
    · rename_i ok
      have paid : bill.ok = true := by simpa using ok
      obtain ⟨r, run, calls, status⟩ :=
        update_exact _ _ v (decide (fault = bill.calls.length + 1)) good key
      have last : (extra t k v).calls.length ≤ 1 :=
        (growth_exact _ _ _ false (good.room (bucket k)) (good.budget (bucket k))).2.1
      obtain ⟨request, endAt⟩ := final_request bill _ fault paid passed last
      rw [run]
      refine ⟨_, rfl, ?_, ?_⟩
      · exact (congrArg (bill.calls ++ ·) calls).trans request.symm
      · rw [endAt]
        simpa only [decide_eq_true_eq] using status

def Sized : Option Bytes → Prop
  | none => True
  | some xs => xs.length ≤ limit

def Fits (t : TableState) (k : Bytes) (data : Option Bytes) : Prop :=
  k.length ≤ limit ∧ Sized data ∧
    (needsSlot (contents t k) data = true → (t.buckets (bucket k)).length < slots 48)

-- Only put must clone an existing map value before touching the table.
def Eligible (s : State) : Command → Prop
  | .edit k data => depth s.stack < 2 ^ 64 ∧ Fits s.table k data ∧
      (data.isSome = true → Sized (contents s.table k))
  | .undo => match s.stack with
    | [] => True
    | n :: _ => Fits s.table n.key n.previous

theorem push_limit (n : Nat) : (pushBytes n).1 ≤ limit ∧
    ((pushBytes n).2.ok = true ↔ n ≤ limit) := by
  induction n with
  | zero => simp [pushBytes]
  | succ n ih =>
    have paired : ∃ cap prev, pushBytes n = (cap, prev) :=
      ⟨(pushBytes n).1, (pushBytes n).2, rfl⟩
    obtain ⟨cap, prev, h⟩ := paired
    rw [h] at ih
    have cost : prev.ok = true ↔ n ≤ limit := ih.2
    have bound : cap ≤ limit := ih.1
    simp only [pushBytes, h]
    by_cases small : n ≤ limit
    · have fits : n + 1 < 2 ^ 64 := by unfold limit at small; omega
      simp only [cost.mpr small, if_true, WideReserve.interpPlan, ByteReserve.checkedAdd, if_pos fits,
        slots, Nat.div_one]
      by_cases room : n + 1 ≤ cap
      · simp [room, bound, Nat.le_trans room bound, cost.mpr small]
      · by_cases fits' : n + 1 ≤ limit
        · by_cases twice : cap ≤ limit / 2 ∧ cap * 2 > n + 1 <;>
            simp [room, fits', twice] <;> omega
        · simp [room, fits', bound]
    · have bad : prev.ok = false := by simpa using mt cost.mp small
      simp [bad, bound]
      omega

private theorem bulk_limit (xs : Bytes) : (bulk xs).ok = true ↔ xs.length ≤ limit := by
  by_cases z : xs.length = 0
  · simp [bulk, ReadReserve.cost, z]
  · by_cases h : xs.length ≤ limit <;> simp [bulk, ReadReserve.cost, z, h]

private theorem charged (a b : Cost) :
    (charge a b).ok = true ↔ a.ok = true ∧ b.ok = true := by
  cases ok : a.ok <;> simp [charge, ok]

theorem fees_limit (undo : Bool) (k : Bytes) (data old : Option Bytes) :
    (fees undo k data old).ok = true ↔
    k.length ≤ limit ∧ Sized data ∧ (undo = false → data.isSome = true → Sized old) := by
  have pushed : ∀ n, (pushBytes n).2.ok = true ↔ n ≤ limit := fun n => (push_limit n).2
  cases undo <;> cases data <;> cases old <;>
    simp [fees, charged, bulk_limit, pushed, Sized]

private theorem affordable (t : TableState) (k : Bytes) (data : Option Bytes) (good : Sound t) :
    (extra t k data).ok = true ↔
      (needsSlot (contents t k) data = true → (t.buckets (bucket k)).length < slots 48) :=
  (growth_exact _ _ _ false (good.room (bucket k)) (good.budget (bucket k))).2.2.2

theorem eligible (s : State) (cmd : Command) (good : Good s) :
    (forecast s cmd).ok = true ↔ Eligible s cmd := by
  cases cmd with
  | edit k v =>
    by_cases full : depth s.stack ≥ 2 ^ 64
    · simp [forecast, Eligible, full, Nat.not_lt_of_ge full]
    · simp [forecast, Eligible, full, Nat.lt_of_not_ge full, charged, affordable _ _ _ good.1,
        fees_limit, Fits, and_assoc, and_left_comm, and_comm]
  | undo =>
    cases h : s.stack with
    | nil => simp [forecast, Eligible, h]
    | cons n tail =>
      simp [forecast, Eligible, h, charged, affordable _ _ _ good.1, fees_limit, Fits, and_assoc]

theorem no_history (s : State) (fault : Nat) (h : s.stack = []) :
    execute s fault .undo = some ⟨s, .no, []⟩ := by
  simp [execute, h]

private theorem exact_edit (s : State) (k : Bytes) (v saved : Option Bytes) (r : TableRun)
    (fault : Nat) (p : Cost) (h : Exact p fault r.calls (r.reply = .error ())) :
    let out := finishEdit s k v saved r
    Exact p fault out.calls (out.reply = .error) := by
  obtain ⟨state, reply, calls⟩ := r
  cases reply with
  | error e => cases e; simpa [Exact, finishEdit] using h
  | ok old =>
    have success : response v old ≠ .error := by cases v <;> cases old <;> simp [response]
    simpa [finishEdit, Exact, success] using h

theorem execute_exact (s : State) (cmd : Command) (fault : Nat) (good : Good s)
    (legal : allowed cmd) :
    ∃ r, execute s fault cmd = some r ∧
      Exact (forecast s cmd) fault r.calls (r.reply = .error) := by
  cases cmd with
  | edit k v =>
    by_cases full : depth s.stack ≥ 2 ^ 64
    · refine ⟨⟨s, .error, []⟩, by simp [execute, full], ?_⟩
      simp [Exact, forecast, full, issued]
    let saved := if v.isSome then contents s.table k else none
    obtain ⟨r, step, ok⟩ := prepare_exact s.table k v (fees false k v saved) fault good.1 legal
    refine ⟨finishEdit s k v saved r, ?_, ?_⟩
    · have read := TableUpdates.read_view _ k good.1.placed (searchable good.1 legal)
      cases v <;> simp [saved, contents] at step ⊢ <;> simp [execute, full, read, step]
    · simp only [forecast, if_neg full]
      apply exact_edit
      cases v <;> exact ok
  | undo =>
    cases h : s.stack with
    | nil =>
      refine ⟨⟨s, .no, []⟩, no_history _ _ h, ?_⟩
      simp [Exact, forecast, issued, Denied, h]
      omega
    | cons n tail =>
      have key : keyOK n.key := by
        have valid := good.2
        rw [h] at valid
        exact valid.1
      obtain ⟨r, step, ok⟩ := prepare_exact s.table n.key n.previous
        (fees true n.key n.previous none) fault good.1 key
      refine ⟨finishUndo n tail r, by simp [execute, h, step], ?_⟩
      obtain ⟨state, reply, calls⟩ := r
      cases reply <;> simpa [Exact, finishUndo, forecast, h] using ok

theorem failure_iff (s : State) (cmd : Command) (fault : Nat) (r : Result)
    (good : Good s) (legal : allowed cmd) (ran : execute s fault cmd = some r) :
    r.calls = issued (forecast s cmd) fault ∧
      (r.reply = .error ↔ ¬ Eligible s cmd ∨ Denied (forecast s cmd) fault) := by
  obtain ⟨r', same, requests, status⟩ := execute_exact s cmd fault good legal
  rw [ran] at same
  cases Option.some.inj same
  exact ⟨requests, by rw [status, ← eligible _ _ good, Bool.not_eq_true]⟩

theorem granted (s : State) (cmd : Command) (fault : Nat) (good : Good s) (legal : allowed cmd)
    (fits : Eligible s cmd) (grant : fault = 0 ∨ (forecast s cmd).calls.length < fault) :
    ∃ r, execute s fault cmd = some r ∧ r.reply ≠ .error ∧ r.calls = (forecast s cmd).calls := by
  obtain ⟨r, ran, _⟩ := execute_exact s cmd fault good legal
  obtain ⟨calls, status⟩ := failure_iff _ _ _ _ good legal ran
  refine ⟨r, ran, ?_, ?_⟩
  · rw [Ne, status]
    simp only [fits, not_true_eq_false, false_or]
    unfold Denied
    omega
  · rw [calls, issued]
    split
    · rfl
    · exact List.take_of_length_le (by omega)

-- With a reached one-based denial, even the final request for the
-- selected chain is counted, and the caller receives the original state.
theorem refused (s : State) (cmd : Command) (fault : Nat) (good : Good s) (legal : allowed cmd)
    (denied : Denied (forecast s cmd) fault) :
    execute s fault cmd = some ⟨s, .error, (forecast s cmd).calls.take fault⟩ ∧
      ((forecast s cmd).calls.take fault).length = fault := by
  obtain ⟨r, ran, _, _, rollback, _⟩ := execute_correct s cmd fault good legal
  obtain ⟨calls, status⟩ := failure_iff _ _ _ _ good legal ran
  have failed := status.mpr (Or.inr denied)
  have same := rollback failed
  obtain ⟨lo, hi⟩ := denied
  rw [issued, if_neg (Nat.ne_of_gt lo)] at calls
  cases r
  simp only at same failed calls
  simp [ran, same, failed, calls, Nat.min_eq_left hi]

run_cmd do
  checkNativeProofAxioms ``growth_exact
  checkNativeProofAxioms ``prepare_exact
  checkNativeProofAxioms ``push_limit
  checkNativeProofAxioms ``fees_limit
  checkNativeProofAxioms ``eligible
  checkNativeProofAxioms ``no_history
  checkNativeProofAxioms ``execute_exact
  checkNativeProofAxioms ``failure_iff
  checkNativeProofAxioms ``granted
  checkNativeProofAxioms ``refused

end NativeProof.HistoryFailure
