import ProjectedHistory

/-!
Successful operations can carry nonzero failure indices beyond their last
request. Grant every request in the retained history. Even the capacity
of each bucket and the identities of the retained boxes must agree.
-/
namespace NativeProof.HistoryGranted
open GetAllocation (Bytes)
open HistoryRun HistoryTable HistorySequences HistoryReplay HistoryOwnership

def reset (xs : Attempts) : Attempts := xs.map (fun item => (item.1, 0))

-- At the first index after preparation the table sees a denial. This
-- still succeeds if the write uses no new slot or spare capacity suffices.
private theorem spaceCases (len cap : Nat) (need : Bool) :
    space len cap need true = space len cap need false ∨
      (need = true ∧ (space len cap need true).ok = false) := by
  cases need with
  | false => exact .inl rfl
  | true =>
    unfold space
    cases WideReserve.interpPlan len cap 1 48 <;> simp

private theorem grantUpdate (t : TableState) (k : Bytes) (v : Option Bytes) (deny : Bool)
    (r : TableRun) (good : Sound t) (key : keyOK k)
    (actual : update t k v deny = some r) (ok : r.reply ≠ .error ()) :
    update t k v false = some r := by
  cases deny with
  | false => exact actual
  | true =>
    have fits := searchable good key
    simp only [update, TableUpdates.read_view _ _ good.placed fits, Option.bind_eq_bind,
      Option.bind_some, TableUpdates.write_result _ _ _ _ good.placed fits,
      TableUpdates.refused, needsSlot] at actual ⊢
    rcases spaceCases (t.buckets (SearchRead.bucket k)).length (t.capacity (SearchRead.bucket k))
        ((TableUpdates.view t.buckets k).isNone && v.isSome) with same | ⟨need, failed⟩
    · simpa only [same] using actual
    · rw [need] at failed
      simp only [need, failed] at actual
      cases Option.some.inj actual
      exact False.elim (ok rfl)

private theorem grantPrepare (t : TableState) (k : Bytes) (v : Option Bytes) (bill : Cost)
    (f : Nat) (r : TableRun) (good : Sound t) (key : keyOK k)
    (actual : prepare t k v bill f = some r) (ok : r.reply ≠ .error ()) :
    prepare t k v bill 0 = some r ∧ paid bill 0 = paid bill f := by
  rw [RestoreCost.preparePrefix, RestoreCost.prefix] at actual ⊢
  split at actual
  · rename_i done
    have zero : RestoreCost.paid bill 0 = true := by
      simp [RestoreCost.paid, (Bool.and_eq_true_iff.mp done).1]
    refine ⟨?_, zero.trans done.symm⟩
    rw [if_pos zero]
    obtain ⟨out, took, _⟩ := update_sound t k v (decide (f - bill.calls.length = 1)) good key
    rw [took] at actual
    cases Option.some.inj actual
    have same := grantUpdate _ _ _ _ out good key took ok
    rw [Nat.zero_sub, show decide (0 = (1 : Nat)) = false from rfl, same]
    exact actual
  · cases Option.some.inj actual
    exact False.elim (ok rfl)

theorem grantExecute (s : State) (cmd : Command) (f : Nat) (r : Result)
    (good : Good s) (key : allowed cmd) (ran : execute s f cmd = some r)
    (ok : r.reply ≠ .error) :
    execute s 0 cmd = some r ∧ event s cmd 0 r.reply = event s cmd f r.reply := by
  cases cmd with
  | edit k v =>
    by_cases full : depth s.stack ≥ 2 ^ 64
    · simp [execute, full] at ran
      cases ran
      exact False.elim (ok rfl)
    let saved := if v.isSome then contents s.table k else none
    let bill := fees false k v saved
    have read := TableUpdates.read_view _ k good.1.placed (searchable good.1 key)
    have finish (i : Nat) (x : TableRun) (h : prepare s.table k v bill i = some x) :
        execute s i (.edit k v) = some (finishEdit s k v saved x) := by
      cases v <;> simp [bill, saved, contents] at h ⊢ <;> simp [execute, full, read, h]
    obtain ⟨out, took, _⟩ := prepare_sound s.table k v bill f good.1 key
    rw [finish f out took] at ran
    cases Option.some.inj ran
    have success : out.reply ≠ .error () := by
      intro failed
      exact ok (by simp [finishEdit, failed])
    obtain ⟨same, paidEq⟩ := grantPrepare _ _ _ _ _ _ good.1 key took success
    have old : bill = fees false k v (contents s.table k) := by cases v <;> rfl
    rw [old] at paidEq
    exact ⟨finish _ _ same, by simp only [event, paidEq]⟩
  | undo =>
    refine ⟨?_, rfl⟩
    cases h : s.stack with
    | nil => simpa [execute, h] using ran
    | cons n ns =>
      have valid := good.2
      rw [h] at valid
      obtain ⟨out, took, _⟩ := prepare_sound s.table n.key n.previous
        (fees true n.key n.previous none) f good.1 valid.1
      simp [execute, h, took] at ran
      subst r
      have success : out.reply ≠ .error () := by
        intro failed
        exact ok (by simp [finishUndo, failed])
      have same := (grantPrepare _ _ _ _ _ _ good.1 valid.1 took success).1
      simp [execute, h, same]

-- No failures remain, so every operation preserves its event as well
-- as the whole result. Thus even the ledger is identical after reset.
theorem all_granted (s : State) (l : Ledger) (xs : Attempts) (last : State) (ledger : Ledger)
    (rs : List Reply) (requests : List (List Nat))
    (good : Good s) (keys : legal xs) (owned : Balanced l s.stack)
    (actual : mixed s l xs = some (last, ledger, rs, requests)) (ok : .error ∉ rs) :
    mixed s l (reset xs) = some (last, ledger, rs, requests) := by
  induction xs generalizing s l rs requests with
  | nil => exact actual
  | cons item xs ih =>
    obtain ⟨cmd, f⟩ := item
    have key : allowed cmd := keys _ (List.mem_cons_self ..)
    have tailKeys : legal xs := fun x hx => keys x (List.mem_cons_of_mem _ hx)
    obtain ⟨r, took, valid⟩ := execute_correct s cmd f good key
    have after := balance _ _ _ _ owned (transfer _ _ _ _ good key took)
    simp only [mixed, step_eq _ _ _ _ good key owned, took, Option.map_some,
      Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at actual
    obtain ⟨⟨_, _, replies, calls⟩, tail, eq⟩ := actual
    cases Option.some.inj eq
    have headOk : r.reply ≠ .error := fun bad => ok (List.mem_cons.mpr (.inl bad.symm))
    have tailOk : .error ∉ replies := fun bad => ok (List.mem_cons_of_mem _ bad)
    have rest := ih _ _ _ _ valid.1 tailKeys after tail tailOk
    obtain ⟨granted, same⟩ := grantExecute _ _ _ _ good key took headOk
    change mixed s l ((cmd, 0) :: reset xs) = _
    simp [mixed, step_eq _ _ _ _ good key owned, granted, same, rest]

private theorem legal_kept (xs : Attempts) (rs : List Reply) (keys : legal xs) :
    legal (kept xs rs) := by
  induction xs generalizing rs with
  | nil => simp [kept, legal]
  | cons x xs ih =>
    cases rs with
    | nil => simp [kept, legal]
    | cons r rs =>
      have tail := ih rs (fun y hy => keys y (List.mem_cons_of_mem _ hy))
      rw [kept]
      split
      · exact tail
      · exact List.forall_mem_cons.mpr ⟨keys _ (List.mem_cons_self ..), tail⟩

-- The retry run may have issued extra boxes before failing. Only the
-- two retained histories are required to finish with the same ledger.
theorem granted_retries (s : State) (l : Ledger) (xs : Attempts)
    (last : State) (ledger : Ledger) (rs : List Reply) (requests : List (List Nat))
    (good : Good s) (keys : legal xs) (owned : Balanced l s.stack)
    (actual : mixed s l xs = some (last, ledger, rs, requests)) :
    ∃ final, mixed s l (kept xs rs) = some (last, final, answers rs, successful rs requests) ∧
      mixed s l (reset (kept xs rs)) = some (last, final, answers rs, successful rs requests) ∧
      (ids final ++ final.released).Nodup := by
  obtain ⟨_, _, _, final, clean, uniqueIds⟩ :=
    projected_retries _ _ _ _ _ _ _ good keys owned actual
  exact ⟨final, clean, all_granted _ _ _ _ _ _ _ good (legal_kept _ _ keys) owned clean
    (by simp [answers]), uniqueIds⟩

run_cmd do
  checkNativeProofAxioms ``grantExecute
  checkNativeProofAxioms ``all_granted
  checkNativeProofAxioms ``granted_retries

end NativeProof.HistoryGranted
