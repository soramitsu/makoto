import HistoryCapacity

/-!
Public get at any point in a history. Derive the word bound on every
value in the selected bucket from reachable snapshots. The caller may
supply any allocator stream, even one refusing the first or second copy.
-/
namespace NativeProof.HistoryReads
open GetAllocation SearchRead HistoryTable HistoryRun HistorySequences HistoryCapacity
open TableUpdates (chainValid)

private theorem in_chain (xs : Chain) (i : Fin 4) (ok : chainValid i xs)
    (e : Bytes × Bytes) (mem : e ∈ xs) :
    bucket e.1 = i ∧ first xs e.1 = some e.2 := by
  induction xs with
  | nil => contradiction
  | cons h xs ih =>
    rcases List.mem_cons.mp mem with same | rest
    · subst e
      exact ⟨ok.1, by simp [first]⟩
    obtain ⟨index, lookup⟩ := ih ok.2.2 rest
    have diff : h.1 ≠ e.1 := by
      intro eq
      rw [← eq, ok.2.1] at lookup
      contradiction
    exact ⟨index, by simpa [first, diff] using lookup⟩

theorem value_bound (s : State) (good : Good s) (bounds : ReachableBounds s) (i : Fin 4)
    (e : Bytes × Bytes) (mem : e ∈ s.table.buckets i) : e.2.length < 2 ^ 64 := by
  obtain ⟨slot, found⟩ := in_chain _ _ (good.1.placed i) e mem
  have sized : HistoryFailure.Sized (contents s.table e.1) :=
    (bounds.2 _ (List.mem_cons_self ..)).1 _
  rw [contents, TableUpdates.view_eq _ good.1.placed, slot, found] at sized
  exact Nat.lt_of_le_of_lt (show e.2.length ≤ ByteReserve.limit from sized) (by decide)

def observes (s : State) (fallback q : Bytes) (a : ReadReserve.Answers)
    (r : ReadReserve.Observation) : Prop :=
  ∃ key value, ReadReserve.execute (table s.table.buckets fallback) q a key value = some r

theorem get_reply (s : State) (good : Good s) (bounds : ReachableBounds s)
    (fallback q : Bytes) (key : keyOK q) (a : ReadReserve.Answers) (r : ReadReserve.Observation) :
    observes s fallback q a r ↔ predicted q (contents s.table q) a = r :=
  TableUpdates.read_reply _ _ _ good.1.placed (searchable good.1 key)
    (value_bound s good bounds _) a r

theorem get_after (xs : Attempts) (s : State) (rs : List Reply)
    (legalInputs : legal xs) (ran : run start xs = some (s, rs))
    (fallback q : Bytes) (key : keyOK q) (a : ReadReserve.Answers) (r : ReadReserve.Observation) :
    observes s fallback q a r ↔
      predicted q ((replay (model start) ((kept xs rs).map Prod.fst)).1.1 q) a = r := by
  have ok := run_sound _ _ _ _ start_good legalInputs ran
  have bounds := after_many _ _ _ _ start_good legalInputs start_bounds ran
  rw [ok.snapshots]
  exact get_reply _ ok.good bounds _ _ key _ _

-- Each invocation has its own allocator answers. Both failed and
-- successful reads may be followed by more reads, writes and undos.
inductive Request where
  | query (key : Bytes) (answers : ReadReserve.Answers)
  | change (cmd : Command) (fault : Nat)

abbrev Response := Sum ReadReserve.Observation Reply

def valid : List Request → Prop
  | [] => True
  | .query q _ :: xs => keyOK q ∧ valid xs
  | .change cmd _ :: xs => allowed cmd ∧ valid xs

def attempts : List Request → Attempts
  | [] => []
  | .query .. :: xs => attempts xs
  | .change cmd f :: xs => (cmd, f) :: attempts xs

def replies : List Response → List Reply
  | [] => []
  | .inl _ :: rs => replies rs
  | .inr r :: rs => r :: replies rs

def session (fallback : Bytes) (s : State) : List Request → State → List Response → Prop
  | [], last, [] => last = s
  | .query q a :: xs, last, .inl r :: rs =>
    observes s fallback q a r ∧ session fallback s xs last rs
  | .change cmd f :: xs, last, .inr r :: rs =>
    ∃ result, execute s f cmd = some result ∧ r = result.reply ∧
      session fallback result.state xs last rs
  | _, _, _ => False

-- A failed write leaves the abstract map and all older snapshots intact.
-- The reference never looks inside a bucket or a physical undo record.
def agrees (m : Model) : List Request → Model → List Response → Prop
  | [], last, [] => last = m
  | .query q a :: xs, last, .inl r :: rs =>
    predicted q (m.1 q) a = r ∧ agrees m xs last rs
  | .change cmd _ :: xs, last, .inr r :: rs =>
    if r = .error then agrees m xs last rs
    else (accept m cmd).1 = r ∧ agrees (accept m cmd).2 xs last rs
  | _, _, _ => False

theorem total (fallback : Bytes) (xs : List Request) (s : State) (good : Good s)
    (bounds : ReachableBounds s) (inputs : valid xs) :
    ∃ last rs, session fallback s xs last rs := by
  induction xs generalizing s with
  | nil => exact ⟨s, [], rfl⟩
  | cons x xs ih =>
    cases x with
    | query q a =>
      obtain ⟨last, rs, ran⟩ := ih s good bounds inputs.2
      exact ⟨last, .inl (predicted q (contents s.table q) a) :: rs,
        (get_reply s good bounds fallback q inputs.1 a _).mpr rfl, ran⟩
    | change cmd f =>
      obtain ⟨r, ran, ok⟩ := execute_correct s cmd f good inputs.1
      have next := preserve s cmd f r good inputs.1 bounds ran
      obtain ⟨last, rs, rest⟩ := ih r.state ok.1 next inputs.2
      exact ⟨last, .inr r.reply :: rs, r, ran, rfl, rest⟩

theorem interleaved (fallback : Bytes) (xs : List Request) (s last : State) (rs : List Response)
    (good : Good s) (bounds : ReachableBounds s) (inputs : valid xs)
    (ran : session fallback s xs last rs) :
    run s (attempts xs) = some (last, replies rs) ∧ agrees (model s) xs (model last) rs := by
  induction xs generalizing s rs with
  | nil =>
    cases rs with
    | nil => change last = s at ran; subst last; exact ⟨rfl, rfl⟩
    | cons => contradiction
  | cons x xs ih =>
    cases rs with
    | nil => cases x <;> contradiction
    | cons r rs =>
      cases x with
      | query q a =>
        cases r with
        | inr => contradiction
        | inl answer =>
          obtain ⟨rest, matchesModel⟩ := ih _ _ good bounds inputs.2 ran.2
          exact ⟨rest, (get_reply s good bounds fallback q inputs.1 a answer).mp ran.1, matchesModel⟩
      | change cmd f =>
        cases r with
        | inl => contradiction
        | inr reply =>
          obtain ⟨r, step, rfl, later⟩ := ran
          obtain ⟨r', same, ok⟩ := execute_correct s cmd f good inputs.1
          rw [step] at same
          cases Option.some.inj same
          have next := preserve s cmd f r good inputs.1 bounds step
          obtain ⟨rest, matchesModel⟩ := ih _ _ ok.1 next inputs.2 later
          refine ⟨by simp [run, attempts, step, rest, replies], ?_⟩
          simp only [agrees]
          split
          next failed => rw [ok.2.2.1 failed] at matchesModel; exact matchesModel
          next accepted => rw [← ok.2.2.2 accepted]; exact ⟨rfl, matchesModel⟩

run_cmd do
  checkNativeProofAxioms ``value_bound
  checkNativeProofAxioms ``get_reply
  checkNativeProofAxioms ``get_after
  checkNativeProofAxioms ``total
  checkNativeProofAxioms ``interleaved

end NativeProof.HistoryReads
