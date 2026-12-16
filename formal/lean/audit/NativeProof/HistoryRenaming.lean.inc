import ProjectedHistory

/-!
Removing failed attempts can change the token numbers of subsequent
successful edits. Match each clean token to the corresponding original
one in issuance order. The same map must work for the remaining live
chain and the entire log of pops, including tokens already live on entry.
-/
namespace NativeProof.HistoryRenaming
open HistoryRun HistorySequences HistoryOwnership HistoryReplay

def record (l : Ledger) (lost : List Nat) (ev : Event) :=
  if ev = .discard then (l.issued + 1) :: lost else lost

-- Collect the temporary boxes in the same newest-first order as the
-- release log. This uses the operation and its outcome at each call,
-- independently of any comparison of the two final ledgers.
def omitted (s : State) (l : Ledger) (lost : List Nat) : Attempts → Option (List Nat)
  | [] => some lost
  | (cmd, f) :: xs => do
    let r ← execute s f cmd
    let ev := event s cmd f r.reply
    omitted r.state (advance l ev) (record l lost ev) xs

def keep (lost xs : List Nat) := xs.filter fun i => decide (i ∉ lost)
def dropped (lost xs : List Nat) := xs.filter fun i => decide (i ∈ lost)

def relabel (rename : Nat → Nat) (p : Nat × Node) := (rename p.1, p.2)

structure Matches (initial : Nat) (original clean : Ledger)
    (lost : List Nat) (rename : Nat → Nat) : Prop where
  before : initial ≤ clean.issued
  ordered : ∀ i j, i < j → rename i < rename j
  fixed : ∀ i, i ≤ initial → rename i = i
  future : ∀ j, rename (clean.issued + 1 + j) = original.issued + 1 + j
  size : original.issued = clean.issued + lost.length
  issued : keep lost (numbers original.issued) = (numbers clean.issued).map rename
  live : original.live = clean.live.map (relabel rename)
  pops : keep lost original.released = clean.released.map rename
  discards : dropped lost original.released = lost

private theorem numbered (n : Nat) : ∀ i ∈ numbers n, i ≤ n := by
  induction n with
  | zero => simp [numbers]
  | succ n ih => simp [numbers]; exact fun i h => Nat.le_succ_of_le (ih i h)

private theorem bound {l : Ledger} {ns : Stack} (h : Balanced l ns)
    {i : Nat} (mem : i ∈ ids l ++ l.released) : i ≤ l.issued :=
  numbered _ _ (h.accounted.mem_iff.mp mem)

private theorem releasedBound {l : Ledger} {ns : Stack} (h : Balanced l ns) :
    ∀ i ∈ l.released, i ≤ l.issued :=
  fun _ mem => bound h (List.mem_append.mpr (.inr mem))

variable {initial : Nat} {a b : Ledger} {lost : List Nat} {f : Nat → Nat} {ns : Stack}

private theorem identity (l : Ledger) : Matches l.issued l l [] id := by
  constructor <;> simp [keep, dropped, show relabel id = id from rfl]

private theorem releasedOfLost (m : Matches initial a b lost f)
    {i : Nat} (mem : i ∈ lost) : i ∈ a.released := by
  have occurs : i ∈ dropped lost a.released := m.discards.symm ▸ mem
  exact (List.mem_filter.mp occurs).1

private theorem fresh (m : Matches initial a b lost f) (ha : Balanced a ns) :
    a.issued + 1 ∉ lost := by
  intro mem
  exact Nat.not_succ_le_self _ (releasedBound ha _ (releasedOfLost m mem))

private theorem link (m : Matches initial a b lost f) (ha : Balanced a ns) (n : Node) :
    Matches initial (advance a (.link n)) (advance b (.link n)) lost f := by
  have next := m.future 0
  simp only [Nat.add_zero] at next
  refine ⟨Nat.le_succ_of_le m.before, m.ordered, m.fixed, ?_, ?_, ?_, ?_, m.pops, m.discards⟩
  · intro j
    simpa [advance, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using m.future (1 + j)
  · simp only [advance]
    rw [m.size]
    omega
  · have same := m.issued
    simp [advance, numbers, keep, fresh m ha, next] at same ⊢
    exact same
  · simp [advance, m.live, relabel, next]

private theorem pop (m : Matches initial a b lost f) (ha : Balanced a ns) :
    Matches initial (advance a .pop) (advance b .pop) lost f := by
  obtain ⟨i, al, ar⟩ := a
  obtain ⟨j, bl, br⟩ := b
  have live : al = bl.map (relabel f) := m.live
  subst al
  cases bl with
  | nil => exact m
  | cons p rest =>
    have notLost : f p.1 ∉ lost := by
      intro mem
      have disjoint := (List.nodup_append.mp (unique _ _ ha)).2.2
      exact disjoint (f p.1) (by simp [ids, relabel]) (f p.1) (releasedOfLost m mem) rfl
    refine ⟨m.before, m.ordered, m.fixed, m.future, m.size, m.issued, rfl, ?_, ?_⟩
    · simpa [advance, keep, relabel, notLost] using m.pops
    · simpa [advance, dropped, relabel, notLost] using m.discards

-- A granted but discarded box inserts one gap precisely at the next
-- original token. Names of already issued tokens must remain stable.
private def skip (n : Nat) (rename : Nat → Nat) (i : Nat) :=
  if i ≤ n then rename i else rename i + 1

private theorem oldNames (n : Nat) (xs : List Nat) (bounded : ∀ i ∈ xs, i ≤ n) :
    xs.map (skip n f) = xs.map f :=
  List.map_congr_left (fun i mem => if_pos (bounded i mem))

private theorem oldFilters (n : Nat) (xs : List Nat) (bounded : ∀ i ∈ xs, i ≤ n) :
    keep ((n + 1) :: lost) xs = keep lost xs ∧ dropped ((n + 1) :: lost) xs = dropped lost xs := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons i xs ih =>
    have ne : i ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le (bounded i (by simp)))
    obtain ⟨left, right⟩ := ih (fun j mem => bounded j (List.mem_cons_of_mem _ mem))
    unfold keep at left
    unfold dropped at right
    simp only [keep, dropped, List.filter_cons, left, right]
    simp [ne]

private theorem discard (m : Matches initial a b lost f) (ha : Balanced a ns) (hb : Balanced b ns) :
    Matches initial (advance a .discard) b ((a.issued + 1) :: lost) (skip b.issued f) := by
  refine ⟨m.before, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j lt
    have := m.ordered i j lt
    unfold skip
    split <;> split <;> omega
  · intro i hi
    exact (if_pos (Nat.le_trans hi m.before) : skip b.issued f i = f i).trans (m.fixed i hi)
  · intro j
    simp only [advance, skip, if_neg (show ¬ b.issued + 1 + j ≤ b.issued by omega), m.future]
    omega
  · simp only [advance, List.length_cons]
    rw [m.size, Nat.add_assoc]
  · have same := (oldFilters (lost := lost) a.issued _ (numbered a.issued)).1
    rw [oldNames _ _ (numbered b.issued), ← m.issued, ← same]
    simp [advance, numbers, keep]
  · change a.live = _
    rw [m.live]
    apply List.map_congr_left
    intro p mem
    have hi : p.1 ≤ b.issued := bound hb (List.mem_append.mpr
      (.inl (List.mem_map.mpr ⟨p, mem, rfl⟩)))
    simp [relabel, skip, hi]
  · have same := (oldFilters (lost := lost) a.issued _ (releasedBound ha)).1
    rw [oldNames _ _ (releasedBound hb), ← m.pops, ← same]
    simp [advance, keep]
  · have same := (oldFilters (lost := lost) a.issued _ (releasedBound ha)).2.trans m.discards
    unfold dropped at same
    simp only [advance, dropped, List.filter_cons, same]
    simp

private def retained : Event → Event
  | .discard => .stay
  | ev => ev

private theorem together (m : Matches initial a b lost f) (ha : Balanced a ns) (hb : Balanced b ns)
    (ev : Event) :
    ∃ g, Matches initial (advance a ev) (advance b (retained ev)) (record a lost ev) g := by
  cases ev with
  | stay => exact ⟨_, m⟩
  | link n => exact ⟨_, link m ha n⟩
  | pop => exact ⟨_, pop m ha⟩
  | discard => exact ⟨_, discard m ha hb⟩

-- A discard is possible only on a failed edit that reached a granted box.
theorem temporary (s : State) (cmd : Command) (fault : Nat) (r : Reply)
    (h : event s cmd fault r = .discard) :
    r = .error ∧ ∃ k v, cmd = .edit k v ∧
      let bill := fees false k v (HistoryTable.contents s.table k)
      bill.calls.getLast? = some 72 ∧ (fault = 0 ∨ bill.calls.length < fault) := by
  cases cmd with
  | undo => simp [event] at h; split at h <;> contradiction
  | edit k v =>
    refine ⟨?_, k, v, rfl, granted_box s k v fault r (by rw [h]; simp)⟩
    simp only [event] at h
    split at h
    · contradiction
    split at h
    · split at h
      · assumption
      · contradiction
    · contradiction

private theorem retention (s : State) (cmd : Command) (fault : Nat) (r : Reply) :
    retained (event s cmd fault r) =
      if r = .error then .stay else event s cmd fault r := by
  by_cases err : r = .error
  · subst r
    cases cmd with
    | undo => rfl
    | edit k v =>
      simp only [event, ↓reduceIte]
      split
      · rfl
      · split <;> rfl
  · rw [if_neg err]
    cases h : event s cmd fault r with
    | discard => exact (err (temporary _ _ _ _ h).1).elim
    | stay | link | pop => rfl

-- Walk the original attempts once. An erased failure keeps the saved
-- state and all old identities. When it consumed a box, only future
-- names move up by one. A successful pop moves the matching two head
-- tokens into the two release logs at the same step.
private theorem compare (xs : Attempts) (s : State) (last : State) (x y : Ledger)
    (rs : List Reply) (calls : List (List Nat))
    (good : Good s) (keys : legal xs) (ha : Balanced a s.stack) (hb : Balanced b s.stack)
    (m : Matches initial a b lost f)
    (actual : mixed s a xs = some (last, x, rs, calls))
    (cleaned : mixed s b (kept xs rs) = some (last, y, answers rs, successful rs calls)) :
    ∃ gaps g, omitted s a lost xs = some gaps ∧ Matches initial x y gaps g := by
  induction xs generalizing s a b lost f last x y rs calls with
  | nil =>
    simp [mixed] at actual
    obtain ⟨rfl, rfl, rfl, rfl⟩ := actual
    simp [kept, mixed, answers, successful] at cleaned
    subst y
    exact ⟨_, _, rfl, m⟩
  | cons item xs ih =>
    obtain ⟨cmd, fault⟩ := item
    have input : allowed cmd := keys _ (List.mem_cons_self ..)
    have rest : legal xs := fun z hz => keys _ (List.mem_cons_of_mem _ hz)
    obtain ⟨r, ran, stable, _, rollback, _⟩ := execute_correct s cmd fault good input
    have change := transfer s cmd fault r good input ran
    have next := balance _ _ _ _ ha change
    obtain ⟨t, l, replies, requests, tail⟩ := all_attempts xs r.state _ stable rest next
    simp [mixed, step_eq _ _ _ _ good input ha, ran, tail.projected] at actual
    obtain ⟨rfl, rfl, rfl, rfl⟩ := actual
    obtain ⟨g, now⟩ := together m ha hb (event s cmd fault r.reply)
    have other : Balanced (advance b (retained (event s cmd fault r.reply))) r.state.stack ∧
        mixed r.state (advance b (retained (event s cmd fault r.reply))) (kept xs replies) =
          some (t, y, answers replies, successful replies requests) := by
      rw [retention]
      by_cases failed : r.reply = .error
      · rw [if_pos failed, rollback failed]
        exact ⟨hb, by simpa [kept, answers, successful, failed, advance] using cleaned⟩
      · rw [if_neg failed]
        refine ⟨balance _ _ _ _ hb change, ?_⟩
        cases later : mixed r.state (advance b (event s cmd fault r.reply)) (kept xs replies) with
        | none =>
          simp [kept, failed, mixed, step_eq _ _ _ _ good input hb, ran, later] at cleaned
        | some out =>
          obtain ⟨_, _, _, _⟩ := out
          simpa [kept, answers, successful, failed, mixed, step_eq _ _ _ _ good input hb, ran, later]
            using cleaned
    obtain ⟨gaps, h, log, agree⟩ :=
      ih _ _ _ _ _ _ stable rest next other.1 now tail.projected other.2
    exact ⟨gaps, h, by simp [omitted, ran, log], agree⟩

/-- The same strictly increasing map explains every live identity and
every pop in the clean execution. Deleting the temporary discards
preserves the order of both issued tokens and releases. -/
theorem projected_renaming (s : State) (l : Ledger) (xs : Attempts) (last : State)
    (ledger : Ledger) (rs : List Reply) (requests : List (List Nat))
    (good : Good s) (keys : legal xs) (owned : Balanced l s.stack)
    (actual : mixed s l xs = some (last, ledger, rs, requests)) :
    ∃ final lost rename,
      mixed s l (kept xs rs) = some (last, final, answers rs, successful rs requests) ∧
      omitted s l [] xs = some lost ∧ Matches l.issued ledger final lost rename := by
  obtain ⟨_, _, _, final, rerun, _⟩ :=
    projected_retries s l xs last ledger rs requests good keys owned actual
  obtain ⟨gaps, f, log, agreement⟩ :=
    compare xs s last ledger final rs requests good keys owned owned (identity l) actual rerun
  exact ⟨final, gaps, f, rerun, log, agreement⟩

-- Every non-omitted original token has exactly one clean counterpart.
-- Conversely none of the temporary boxes has a clean name.
theorem counterpart (m : Matches initial a b lost f) (i : Nat) (issued : i ∈ numbers a.issued) :
    i ∉ lost ↔ ∃ j ∈ numbers b.issued, f j = i ∧ ∀ k, f k = i → k = j := by
  constructor
  · intro retainedId
    have visible : i ∈ keep lost (numbers a.issued) :=
      List.mem_filter.mpr ⟨issued, decide_eq_true retainedId⟩
    rw [m.issued] at visible
    obtain ⟨j, hj, eq⟩ := List.mem_map.mp visible
    refine ⟨j, hj, eq, ?_⟩
    intro k same
    rcases Nat.lt_trichotomy k j with lt | equal | gt
    · exact (Nat.ne_of_lt (m.ordered _ _ lt) (same.trans eq.symm)).elim
    · exact equal
    · exact (Nat.ne_of_lt (m.ordered _ _ gt) (eq.trans same.symm)).elim
  · rintro ⟨j, hj, eq, _⟩
    have visible : i ∈ (numbers b.issued).map f := List.mem_map.mpr ⟨j, hj, eq⟩
    rw [← m.issued] at visible
    exact of_decide_eq_true (List.mem_filter.mp visible).2

theorem renamed_attempts (xs : Attempts) (s : State) (l : Ledger)
    (good : Good s) (keys : legal xs) (owned : Balanced l s.stack) :
    ∃ last ledger rs requests final gaps rename,
      mixed s l xs = some (last, ledger, rs, requests) ∧
      mixed s l (kept xs rs) = some (last, final, answers rs, successful rs requests) ∧
      omitted s l [] xs = some gaps ∧ Matches l.issued ledger final gaps rename := by
  obtain ⟨last, ledger, rs, requests, full⟩ := all_attempts xs s l good keys owned
  obtain ⟨final, gaps, rename, ok⟩ :=
    projected_renaming s l xs last ledger rs requests good keys owned full.projected
  exact ⟨last, ledger, rs, requests, final, gaps, rename, full.projected, ok⟩

run_cmd do
  checkNativeProofAxioms ``temporary
  checkNativeProofAxioms ``projected_renaming
  checkNativeProofAxioms ``counterpart
  checkNativeProofAxioms ``renamed_attempts

end NativeProof.HistoryRenaming
