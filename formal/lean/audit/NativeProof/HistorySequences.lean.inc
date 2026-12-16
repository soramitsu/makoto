import HistoryRun

/-!
Induction over arbitrary public write and undo attempts. Failures can be
interleaved with other commands. Removing them leaves the exact same
final table, capacities and history, and the same successful results.
-/
namespace NativeProof.HistorySequences
open GetAllocation HistoryTable HistoryRun

abbrev Attempts := List (Command × Nat)
abbrev Output := State × List Reply

def run (s : State) : Attempts → Option Output
  | [] => some (s, [])
  | (cmd, fault) :: rest => do
    let r ← execute s fault cmd
    let (after, replies) ← run r.state rest
    return (after, r.reply :: replies)

def legal (xs : Attempts) := ∀ item ∈ xs, allowed item.1

def kept : Attempts → List Reply → Attempts
  | x :: xs, r :: rs => if r = .error then kept xs rs else x :: kept xs rs
  | _, _ => []

def answers (rs : List Reply) := rs.filter (fun r => r != .error)

-- The reference operation uses whole-map snapshots, without hash buckets,
-- allocation requests, stored depths or single-key undo records.
def replay (m : Model) : List Command → Model × List Reply
  | [] => (m, [])
  | cmd :: rest =>
    let (r, next) := accept m cmd
    let (last, rs) := replay next rest
    (last, r :: rs)

def origin (m : Model) : Contents := m.2.getLast?.getD m.1

theorem origin_step (m : Model) (cmd : Command) : origin (accept m cmd).2 = origin m := by
  obtain ⟨current, history⟩ := m
  cases cmd with
  | edit k data =>
    cases history with
    | nil => rfl
    | cons old tail => simp [origin, accept, List.getLast?_cons]
  | undo =>
    cases history with
    | nil => rfl
    | cons old tail =>
      cases tail with
      | nil => rfl
      | cons _ _ => simp [origin, accept, List.getLast?_cons]

theorem origin_replay (m : Model) (xs : List Command) : origin (replay m xs).1 = origin m := by
  induction xs generalizing m with
  | nil => rfl
  | cons cmd xs ih =>
    change origin (replay (accept m cmd).2 xs).1 = origin m
    rw [ih, origin_step]

structure Corresponds (s : State) (xs : Attempts) (last : State) (rs : List Reply) : Prop where
  good : Good last
  count : rs.length = xs.length
  capacities : ∀ i, s.table.capacity i ≤ last.table.capacity i
  retried : run s (kept xs rs) = some (last, answers rs)
  snapshots : replay (model s) ((kept xs rs).map Prod.fst) = (model last, answers rs)

theorem histories (xs : Attempts) (s : State) (good : Good s) (keys : legal xs) :
    ∃ last rs, run s xs = some (last, rs) ∧ Corresponds s xs last rs := by
  induction xs generalizing s with
  | nil => exact ⟨s, [], rfl, good, rfl, fun _ => Nat.le_refl _, rfl, rfl⟩
  | cons item rest ih =>
    obtain ⟨cmd, fault⟩ := item
    obtain ⟨r, took, stable, caps, failed, success⟩ :=
      execute_correct s cmd fault good (keys _ (List.mem_cons_self ..))
    obtain ⟨last, rs, tail, ok, len, growth, retried, agrees⟩ :=
      ih r.state stable (fun x hx => keys x (List.mem_cons_of_mem _ hx))
    refine ⟨last, r.reply :: rs, ?_, ok, congrArg Nat.succ len,
      fun i => Nat.le_trans (caps i) (growth i), ?_, ?_⟩
    · simp [run, took, tail]
    · by_cases err : r.reply = .error
      · rw [failed err] at retried
        simpa [kept, answers, err] using retried
      · simp [kept, err, run, took, retried, answers]
    · by_cases err : r.reply = .error
      · rw [failed err] at agrees
        simpa [kept, answers, err] using agrees
      · simp [kept, err, replay, ← success err, agrees, answers]

theorem run_sound (xs : Attempts) (s last : State) (rs : List Reply)
    (good : Good s) (keys : legal xs) (ran : run s xs = some (last, rs)) :
    Corresponds s xs last rs := by
  obtain ⟨last', rs', same, ok⟩ := histories xs s good keys
  rw [ran] at same
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj same)
  exact ok

theorem origin_preserved (xs : Attempts) (s last : State) (rs : List Reply)
    (good : Good s) (keys : legal xs) (ran : run s xs = some (last, rs)) :
    origin (model last) = origin (model s) := by
  have result := origin_replay (model s) ((kept xs rs).map Prod.fst)
  rw [(run_sound xs s last rs good keys ran).snapshots] at result
  exact result

theorem read_after (xs : Attempts) (s last : State) (rs : List Reply) (q : Bytes)
    (good : Good s) (keys : legal xs) (key : keyOK q) (ran : run s xs = some (last, rs)) :
    SearchExecution.lookup last.table.buckets q =
      some ((replay (model s) ((kept xs rs).map Prod.fst)).1.1 q) := by
  have ok := run_sound xs s last rs good keys ran
  rw [ok.snapshots]
  exact TableUpdates.read_view _ _ ok.good.1.placed (searchable ok.good.1 key)

-- An arbitrary continuation, including one that retries immediately with
-- a different allocator answer, sees exactly the original state.
theorem after_refusal (s : State) (cmd : Command) (fault : Nat) (r : Result)
    (good : Good s) (key : allowed cmd) (tried : execute s fault cmd = some r)
    (error : r.reply = .error) (rest : Attempts) :
    run r.state rest = run s rest := by
  obtain ⟨r', step, _, _, rollback, _⟩ := execute_correct s cmd fault good key
  rw [tried] at step
  cases Option.some.inj step
  rw [rollback error]

run_cmd do
  checkNativeProofAxioms ``origin_step
  checkNativeProofAxioms ``origin_replay
  checkNativeProofAxioms ``histories
  checkNativeProofAxioms ``run_sound
  checkNativeProofAxioms ``origin_preserved
  checkNativeProofAxioms ``read_after
  checkNativeProofAxioms ``after_refusal

end NativeProof.HistorySequences
