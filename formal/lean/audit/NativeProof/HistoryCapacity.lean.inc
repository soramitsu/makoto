import HistoryOwnership
import HistoryFailure

/-!
Why undo never needs to grow a bucket in a store reached from new.
Every saved view once fit into the table. Capacities never decrease,
so a key removed from a full bucket can still be reinserted after
arbitrary intervening operations have been undone. Chain order may differ.
-/
namespace NativeProof.HistoryCapacity
open GetAllocation SearchRead HistoryTable HistoryRun HistorySequences HistoryFailure
open HistoryOwnership (event transfer Change)
open ByteReserve (limit)
open TableUpdates (chainValid)

abbrev keys (xs : Chain) := xs.map Prod.fst

private theorem first_none (xs : Chain) (k : Bytes) : first xs k = none ↔ k ∉ keys xs := by
  induction xs with
  | nil => simp [first, keys]
  | cons e xs ih =>
    by_cases h : e.1 = k
    · simp [first, keys, h]
    · have next : first (e :: xs) k = first xs k := by simp [first, h]
      rw [next, ih]
      simp [keys, Ne.symm h]

private theorem distinct (xs : Chain) (i : Fin 4) (ok : chainValid i xs) : (keys xs).Nodup := by
  induction xs with
  | nil => simp [keys]
  | cons e xs ih =>
    exact List.nodup_cons.mpr ⟨(first_none xs _).mp ok.2.1, ih ok.2.2⟩

private theorem placed (xs : Chain) (i : Fin 4) (ok : chainValid i xs)
    (k : Bytes) (mem : k ∈ keys xs) : bucket k = i := by
  induction xs with
  | nil => contradiction
  | cons e xs ih =>
    rcases List.mem_cons.mp mem with same | rest
    · rw [same]; exact ok.1
    · exact ih ok.2.2 rest

private theorem subset_count (xs ys : List Bytes) (unique : xs.Nodup)
    (all : ∀ k ∈ xs, k ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons k xs ih =>
    obtain ⟨notIn, tail⟩ := List.nodup_cons.mp unique
    have present := all k (by simp)
    have bound : xs.length ≤ (ys.erase k).length := by
      refine ih _ tail (fun q h => ?_)
      have different : q ≠ k := fun eq => notIn (eq ▸ h)
      exact (List.mem_erase_of_ne different).mpr (all _ (List.mem_cons_of_mem _ h))
    have len : 0 < ys.length := List.length_pos_of_mem present
    rw [List.length_erase_of_mem present] at bound
    simp only [List.length_cons]; omega

-- A cardinality bound phrased on a mathematical map. It does not assume
-- any enumeration of that map or a particular order within a bucket.
def Within (cap : Fin 4 → Nat) (m : Contents) : Prop :=
  (∀ q, Sized (m q)) ∧ ∀ i (xs : List Bytes), xs.Nodup →
    (∀ q ∈ xs, bucket q = i ∧ m q ≠ none) → xs.length ≤ cap i

def ReachableBounds (s : State) : Prop :=
  (∀ n ∈ s.stack, n.key.length ≤ limit) ∧
    ∀ m ∈ (model s).1 :: (model s).2, Within s.table.capacity m

theorem now_fits (t : TableState) (ok : Sound t) (sized : ∀ q, Sized (contents t q)) :
    Within t.capacity (contents t) := by
  refine ⟨sized, fun i xs unique members => ?_⟩
  have sub : ∀ q ∈ xs, q ∈ keys (t.buckets i) := by
    intro q h
    obtain ⟨atSlot, found⟩ := members q h
    rw [contents, TableUpdates.view_eq _ ok.placed, atSlot] at found
    exact Classical.byContradiction (mt (first_none _ _).mpr found)
  have count := subset_count xs _ unique sub
  rw [keys, List.length_map] at count
  exact Nat.le_trans count (ok.room _)

theorem start_bounds : ReachableBounds start := by
  refine ⟨by simp [start], ?_⟩
  intro m mem
  have eq : m = contents initial := List.mem_singleton.mp mem
  subst m
  exact now_fits _ initial_sound (fun _ => trivial)

private theorem larger {a b : Fin 4 → Nat} (grow : ∀ i, a i ≤ b i)
    {m : Contents} (fits : Within a m) : Within b m :=
  ⟨fits.1, fun i xs nodup all => Nat.le_trans (fits.2 i xs nodup all) (grow _)⟩

private theorem known_keys (s : State) (cmd : Command) (f : Nat) (r : Result)
    (old : ReachableBounds s) (can : Eligible s cmd)
    (step : Change s.stack (event s cmd f r.reply) r.state.stack) :
    ∀ n ∈ r.state.stack, n.key.length ≤ limit := by
  have kept := old.1
  have added : ∀ n, event s cmd f r.reply = .link n → n.key.length ≤ limit := by
    intro n h
    cases cmd with
    | undo => simp only [event] at h; split at h <;> contradiction
    | edit k v =>
      simp only [event] at h
      split at h
      · contradiction
      split at h
      · split at h
        · contradiction
        · cases h; exact can.2.1.1
      · contradiction
  generalize s.stack = before at kept step
  generalize event s cmd f r.reply = ev at added step
  generalize r.state.stack = after at step ⊢
  cases step with
  | stay | discard => exact kept
  | link ns n => exact List.forall_mem_cons.mpr ⟨added _ rfl, kept⟩
  | pop ns n => exact (List.forall_mem_cons.mp kept).2

theorem preserve (s : State) (cmd : Command) (fault : Nat) (r : Result)
    (good : Good s) (legalCmd : allowed cmd) (old : ReachableBounds s)
    (ran : execute s fault cmd = some r) : ReachableBounds r.state := by
  obtain ⟨r', took, sound, caps, rollback, success⟩ := execute_correct s cmd fault good legalCmd
  rw [ran] at took
  cases Option.some.inj took
  by_cases bad : r.reply = .error
  · rw [rollback bad]; exact old
  have can : Eligible s cmd := by
    by_cases possible : Eligible s cmd
    · exact possible
    · exact False.elim (bad ((failure_iff _ _ _ _ good legalCmd ran).2.mpr (.inl possible)))
  have moved := congrArg Prod.snd (success bad)
  refine ⟨known_keys s cmd fault r old can (transfer _ _ _ _ good legalCmd ran), ?_⟩
  change model r.state = _ at moved
  rw [moved]
  intro m mem
  have current := old.2 _ (List.mem_cons_self ..)
  cases cmd with
  | edit k data =>
    rcases List.mem_cons.mp mem with now | past
    · have actual : m = contents r.state.table := now.trans (congrArg Prod.fst moved).symm
      rw [actual]
      apply now_fits _ sound.1
      intro q
      have view : contents r.state.table = HistoryTable.set (model s).1 k data := congrArg Prod.fst moved
      rw [view, HistoryTable.set]
      split
      · exact can.2.1.2.1
      · exact current.1 _
    · exact larger caps (old.2 _ past)
  | undo =>
    simp only [accept] at mem
    split at mem
    · exact larger caps (old.2 _ mem)
    next prev tail eq =>
      apply larger caps
      apply old.2
      rw [eq]
      exact List.mem_cons_of_mem _ mem

theorem after_many (xs : Attempts) (s last : State) (rs : List Reply) (good : Good s)
    (legalInputs : legal xs) (old : ReachableBounds s) (ran : run s xs = some (last, rs)) :
    ReachableBounds last := by
  induction xs generalizing s last rs with
  | nil =>
    simp [run] at ran
    rw [← ran.1]; exact old
  | cons item rest ih =>
    obtain ⟨cmd, f⟩ := item
    have input : allowed cmd := legalInputs _ (List.mem_cons_self ..)
    obtain ⟨r, took, ok⟩ := execute_correct s cmd f good input
    have next := preserve _ _ _ _ good input old took
    have remaining : legal rest := fun x hx => legalInputs x (List.mem_cons_of_mem _ hx)
    obtain ⟨last', rs', tail, _⟩ := histories rest r.state ok.1 remaining
    simp [run, took, tail] at ran
    rw [← ran.1]
    exact ih _ _ _ ok.1 remaining next tail

theorem spare_slot (s : State) (node : Node) (tail : Stack) (head : s.stack = node :: tail)
    (good : Good s) (bounds : ReachableBounds s)
    (need : needsSlot (contents s.table node.key) node.previous = true) :
    (s.table.buckets (bucket node.key)).length < s.table.capacity (bucket node.key) := by
  have saved : Within s.table.capacity (HistoryTable.set (contents s.table) node.key node.previous) := by
    apply bounds.2
    simp [model, head, prior]
  have absent : contents s.table node.key = none := by
    simpa [needsSlot] using (Bool.and_eq_true _ _ |>.mp need).1
  have present : node.previous ≠ none := by
    exact Option.ne_none_iff_isSome.mpr (Bool.and_eq_true _ _ |>.mp need).2
  let i := bucket node.key
  let xs := s.table.buckets i
  have chain := good.1.placed i
  have miss : node.key ∉ keys xs := by
    rw [contents, TableUpdates.view_eq _ good.1.placed] at absent
    exact (first_none _ _).mp absent
  have unique := List.nodup_cons.mpr ⟨miss, distinct xs i chain⟩
  have result := saved.2 i _ unique
  have enough : (node.key :: keys xs).length ≤ s.table.capacity i := by
    apply result
    intro q mem
    rcases List.mem_cons.mp mem with same | other
    · subst q
      exact ⟨rfl, by simp [HistoryTable.set, present]⟩
    have belongs := placed _ _ chain _ other
    have different : q ≠ node.key := fun eq => miss (eq ▸ other)
    refine ⟨belongs, ?_⟩
    rw [HistoryTable.set, if_neg different, contents, TableUpdates.view_eq _ good.1.placed, belongs]
    exact fun h => (first_none _ _).mp h other
  simpa [keys, xs, i] using enough

def restoreCost : Stack → Cost
  | [] => ⟨true, []⟩
  | n :: _ => fees true n.key n.previous none

-- An undo can fail while cloning the key or rebuilding the value.
-- There is no additional bucket allocation and no new history box.
theorem undo_cost (s : State) (good : Good s) (bounds : ReachableBounds s) :
    Eligible s .undo ∧ forecast s .undo = restoreCost s.stack := by
  cases head : s.stack with
  | nil => simp [Eligible, forecast, head, restoreCost]
  | cons node tail =>
    have saved : Within s.table.capacity (HistoryTable.set (contents s.table) node.key node.previous) := by
      apply bounds.2
      simp [model, head, prior]
    have room := spare_slot s node tail head good bounds
    have noGrowth : extra s.table node.key node.previous = ⟨true, []⟩ := by
      unfold extra
      cases h : needsSlot (contents s.table node.key) node.previous with
      | false => rfl
      | true => simp [growth, room h]
    constructor
    · simp only [Eligible, head]
      exact ⟨bounds.1 node (by simp [head]), by simpa [HistoryTable.set] using saved.1 node.key,
        fun h => Nat.lt_of_lt_of_le (room h) (good.1.budget _)⟩
    · simp only [forecast, head, restoreCost, noGrowth]
      generalize fees true node.key node.previous none = p
      cases p with
      | mk ok calls => cases ok <;> simp [charge]

theorem undo_after (xs : Attempts) (last : State) (rs : List Reply) (inputs : legal xs)
    (ran : run start xs = some (last, rs)) :
    forecast last .undo = restoreCost last.stack ∧
    ∃ r, execute last 0 .undo = some r ∧ r.reply ≠ .error ∧ r.calls = (restoreCost last.stack).calls := by
  have good := (run_sound _ _ _ _ start_good inputs ran).good
  have bounds := after_many _ _ _ _ start_good inputs start_bounds ran
  obtain ⟨can, exactCost⟩ := undo_cost last good bounds
  refine ⟨exactCost, ?_⟩
  rw [← exactCost]
  exact granted _ _ _ good trivial can (.inl rfl)


-- Drain by the number of linked nodes, even when a pre-existing stack
-- has gaps in its depth labels. The allocator grants every request here.
theorem drain (count : Nat) (s : State) (good : Good s) (bounds : ReachableBounds s)
    (size : s.stack.length = count) :
    ∃ last, run s (List.replicate count (.undo, 0)) = some (last, List.replicate count .yes) ∧
      last.stack = [] ∧ contents last.table = origin (model s) := by
  induction count generalizing s with
  | zero =>
    have empty := List.length_eq_zero_iff.mp size
    exact ⟨s, rfl, empty, by simp [origin, model, empty, prior]⟩
  | succ count ih =>
    cases head : s.stack with
    | nil => simp [head] at size
    | cons node tail =>
      obtain ⟨r, ran, ok, _⟩ := granted s .undo 0 good trivial (undo_cost s good bounds).1 (.inl rfl)
      obtain ⟨r', same, correct⟩ := execute_correct s .undo 0 good trivial
      rw [ran] at same
      cases Option.some.inj same
      have spec := correct.2.2.2 ok
      have yes : r.reply = .yes := by
        simpa [model, prior, head, accept] using congrArg Prod.fst spec
      have step := transfer s .undo 0 r good trivial ran
      rw [head] at step
      simp only [event, yes, ↓reduceIte] at step
      have popped : r.state.stack = tail := by
        generalize r.state.stack = post at step ⊢
        cases step
        rfl
      have len : r.state.stack.length = count := by
        rw [popped]
        simpa [head] using size
      obtain ⟨last, done, empty, unchanged⟩ :=
        ih _ correct.1 (preserve s .undo 0 r good trivial bounds ran) len
      have before := origin_step (model s) .undo
      rw [← spec] at before
      refine ⟨last, ?_, empty, unchanged.trans before⟩
      simp [List.replicate_succ, run, ran, done, yes]

open HistoryOwnership (Ledger Balanced tracked track drained numbers ids)

-- After an arbitrary reachable prefix the same drain returns to the
-- empty map and accounts for every issued node exactly once.
theorem drain_after (xs : Attempts) (s : State) (rs : List Reply) (legalInputs : legal xs)
    (ran : run start xs = some (s, rs)) (l : Ledger) (owned : Balanced l s.stack) :
    let undos : Attempts := List.replicate s.stack.length (.undo, 0)
    ∃ last ledger,
      run s undos = some (last, List.replicate s.stack.length .yes) ∧
      track s l undos = some (last, ledger) ∧
      last.stack = [] ∧ contents last.table = contents start.table ∧
      ledger.live = [] ∧ List.Perm ledger.released (numbers ledger.issued) ∧
      ledger.released.Nodup := by
  intro undos
  have good := (run_sound _ _ _ _ start_good legalInputs ran).good
  have bounds := after_many _ _ _ _ start_good legalInputs start_bounds ran
  have legalUndo : legal undos := by
    intro item mem
    rw [(List.mem_replicate.mp mem).2]
    exact trivial
  obtain ⟨last, done, empty, eq⟩ := drain _ s good bounds rfl
  obtain ⟨next, replies, ledger, same, seen, ok, unique⟩ := tracked undos s l good legalUndo owned
  rw [show run s undos = _ from done] at same
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj same)
  rw [empty] at ok
  obtain ⟨gone, all⟩ := drained _ ok
  rw [origin_preserved _ _ _ _ start_good legalInputs ran] at eq
  exact ⟨_, _, done, seen, empty, eq, gone, all, by simpa [ids, gone] using unique⟩

run_cmd do
  checkNativeProofAxioms ``now_fits
  checkNativeProofAxioms ``start_bounds
  checkNativeProofAxioms ``preserve
  checkNativeProofAxioms ``after_many
  checkNativeProofAxioms ``spare_slot
  checkNativeProofAxioms ``undo_cost
  checkNativeProofAxioms ``undo_after
  checkNativeProofAxioms ``drain
  checkNativeProofAxioms ``drain_after

end NativeProof.HistoryCapacity
