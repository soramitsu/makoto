import EditExecution
import HistoryCapacity

/-!
State, requests and node identities along arbitrary sequences of the
projected public bodies. Erasing failed attempts must preserve all
successful requests. It can change the numbering of later boxes.
-/
namespace NativeProof.HistoryReplay
open GetAllocation (Bytes)
open HistoryTable HistoryRun HistoryOwnership HistorySequences

def step (s : State) (l : Ledger) (cmd : Command) (f : Nat) : Option (Result × Ledger) :=
  match cmd with
  | .undo => UndoCore.linked s l f
  | .edit k v => EditExecution.linked s l k v f

theorem step_eq (s : State) (l : Ledger) (cmd : Command) (f : Nat)
    (good : Good s) (key : allowed cmd) (owned : Balanced l s.stack) :
    step s l cmd f = (execute s f cmd).map (fun r => (r, advance l (event s cmd f r.reply))) := by
  cases cmd with
  | undo => exact UndoCore.corresponds _ _ _ owned.nodes
  | edit k v => exact EditExecution.corresponds _ _ _ _ _ good key

def mixed (s : State) (l : Ledger) :
    Attempts → Option (State × Ledger × List Reply × List (List Nat))
  | [] => some (s, l, [], [])
  | (cmd, f) :: xs => do
    let (r, next) ← step s l cmd f
    let (last, ledger, replies, requests) ← mixed r.state next xs
    return (last, ledger, r.reply :: replies, r.calls :: requests)

-- This prediction uses the initial state of each call and its budget.
-- It never reads the requests returned by the projected interpreter.
def budgets (s : State) : Attempts → Option (List (List Nat))
  | [] => some []
  | (cmd, f) :: xs => do
    let calls := HistoryFailure.issued (HistoryFailure.forecast s cmd) f
    let r ← execute s f cmd
    let rest ← budgets r.state xs
    return calls :: rest

def successful : List Reply → List (List Nat) → List (List Nat)
  | r :: rs, calls :: tail =>
    if r = .error then successful rs tail else calls :: successful rs tail
  | _, _ => []

structure Agrees (s : State) (l : Ledger) (xs : Attempts) (last : State) (ledger : Ledger)
    (rs : List Reply) (requests : List (List Nat)) : Prop where
  projected : mixed s l xs = some (last, ledger, rs, requests)
  abstractRun : run s xs = some (last, rs)
  tokens : track s l xs = some (last, ledger)
  exactRequests : budgets s xs = some requests
  owned : Balanced ledger last.stack
  clean : ∀ other, Balanced other s.stack → ∃ final,
    mixed s other (kept xs rs) = some (last, final, answers rs, successful rs requests) ∧
    Balanced final last.stack

theorem all_attempts (xs : Attempts) (s : State) (l : Ledger)
    (good : Good s) (legalInputs : legal xs) (owned : Balanced l s.stack) :
    ∃ last ledger rs requests, Agrees s l xs last ledger rs requests := by
  induction xs generalizing s l with
  | nil =>
    exact ⟨s, l, [], [], rfl, rfl, rfl, rfl, owned, fun other valid => ⟨other, rfl, valid⟩⟩
  | cons item xs ih =>
    obtain ⟨cmd, f⟩ := item
    have key : allowed cmd := legalInputs _ (List.mem_cons_self ..)
    obtain ⟨r, took, stable, _, rollback, _⟩ := execute_correct s cmd f good key
    have requests := (HistoryFailure.failure_iff s cmd f r good key took).1
    have change := transfer s cmd f r good key took
    obtain ⟨last, ledger, rs, calls, tail⟩ := ih _ _ stable
      (fun x hx => legalInputs x (List.mem_cons_of_mem _ hx)) (balance _ _ _ _ owned change)
    refine ⟨last, ledger, r.reply :: rs, r.calls :: calls, ?_, ?_, ?_, ?_, tail.owned, ?_⟩
    · simp [mixed, step_eq _ _ _ _ good key owned, took, tail.projected]
    · simp [run, took, tail.abstractRun]
    · simp [track, took, tail.tokens]
    · simp [budgets, took, tail.exactRequests, requests]
    · intro other valid
      by_cases refused : r.reply = .error
      · have clean := tail.clean
        rw [rollback refused] at clean
        simpa [kept, answers, successful, refused] using clean other valid
      · obtain ⟨final, rerun, done⟩ := tail.clean _ (balance _ _ _ _ valid change)
        exact ⟨final, by simp [kept, answers, successful, refused, mixed,
          step_eq _ _ _ _ good key valid, took, rerun], done⟩

-- This specialization can also be applied to an independently supplied
-- outcome, such as the observed sequence checked in HistoryReplay.
theorem projected_retries (s : State) (l : Ledger) (xs : Attempts)
    (last : State) (ledger : Ledger) (rs : List Reply) (requests : List (List Nat))
    (good : Good s) (keys : legal xs) (owned : Balanced l s.stack)
    (actual : mixed s l xs = some (last, ledger, rs, requests)) :
    Corresponds s xs last rs ∧ budgets s xs = some requests ∧
    (ids ledger ++ ledger.released).Nodup ∧
    ∃ final, mixed s l (kept xs rs) = some (last, final, answers rs, successful rs requests) ∧
      (ids final ++ final.released).Nodup := by
  obtain ⟨t, tokens, replies, log, ok⟩ := all_attempts xs s l good keys owned
  have same := ok.projected
  rw [actual] at same
  simp only [Option.some.injEq, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same
  obtain ⟨final, rerun, balanced⟩ := ok.clean _ owned
  exact ⟨run_sound _ _ _ _ good keys ok.abstractRun, ok.exactRequests,
    unique _ _ ok.owned, final, rerun, unique _ _ balanced⟩

run_cmd do
  checkNativeProofAxioms ``step_eq
  checkNativeProofAxioms ``all_attempts
  checkNativeProofAxioms ``projected_retries

end NativeProof.HistoryReplay
