import FreshCore
import MutationExecution
import ObservedHistory

/-!
Run direct calls on one table. The observations include the returned
old value, exact request sizes, and all bucket entries and capacities
after each call. No snapshot is used to restart execution.
-/
namespace NativeProof.TableReplay
open GetAllocation (Bytes)
open HistoryTable SearchRead
open ObservedHistory (Four four index index_four)

structure Input where
  key : Bytes
  value : Option Bytes
  failAt : Nat

structure Report where
  error : Bool
  previous : Option Bytes
  requests : List Nat
  buckets : Four Chain
  capacity : Four Nat
  deriving DecidableEq

def capture (r : TableRun) : Report :=
  let (failed, old) := match r.reply with
    | .error _ => (true, none)
    | .ok v => (false, v)
  ⟨failed, old, r.calls, four r.state.buckets, four r.state.capacity⟩

def decode (r : Report) : TableState := ⟨index r.buckets, index r.capacity⟩

theorem roundtrip (r : TableRun) : decode (capture r) = r.state := by
  cases e : r.reply <;> simp [decode, capture, e, index_four]

def step (impl : MutationExecution.Selection) (t : TableState) (x : Input) :=
  MutationExecution.invoke impl t x.key x.value (decide (x.failAt = 1))

def observe (t : TableState) (x : Input) := (step MutationExecution.core t x).map capture

def execute (impl : MutationExecution.Selection) (t : TableState) : List Input → Option (List Report)
  | [] => some []
  | x :: xs => do
    let r ← step impl t x
    let rest ← execute impl r.state xs
    return capture r :: rest

abbrev replay := execute MutationExecution.core

theorem same (impl : MutationExecution.Selection) (support : MutationExecution.Refines impl)
    (t : TableState) (xs : List Input) (sound : Sound t) (keys : ∀ x ∈ xs, keyOK x.key) :
    execute impl t xs = replay t xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    have valid := keys x (List.mem_cons_self ..)
    obtain ⟨r, ran, ok⟩ := update_sound t x.key x.value (decide (x.failAt = 1)) sound valid
    have preserved : Sound r.state := by
      unfold Outcome at ok
      cases rep : r.reply with
      | ok old =>
        rw [rep] at ok
        exact ok.1
      | error =>
        rw [rep] at ok
        change r.state = t at ok
        rw [ok]
        exact sound
    have tail := ih r.state preserved (fun y hy => keys y (List.mem_cons_of_mem _ hy))
    unfold replay at tail ⊢
    simp only [execute, step, MutationExecution.implements impl support _ _ _ _ sound valid,
      MutationExecution.implements _ MutationExecution.core_refines _ _ _ _ sound valid, ran,
      Option.bind_eq_bind, Option.bind_some, tail]

theorem follow {t : TableState} {x : Input} {xs : List Input} {r : Report} {rs : List Report}
    (actual : observe t x = some r) (tail : replay (decode r) xs = some rs) :
    replay t (x :: xs) = some (r :: rs) := by
  unfold observe at actual
  obtain ⟨out, ran, rfl⟩ := Option.map_eq_some_iff.mp actual
  rw [roundtrip] at tail
  unfold replay at tail ⊢
  simp [execute, ran, tail]

@steps@

-- Reduce the constructor before specializing to the long input list.
private theorem begin_table (f : TableState → Option (List Report)) :
    FreshCore.table.bind f = f initial := by
  rw [FreshCore.table_eq]
  rfl

theorem direct :
    FreshCore.table.bind (fun t => replay t inputs) = some reports :=
  (begin_table (fun t => replay t inputs)).trans confirmed

theorem replay_selected (impl : MutationExecution.Selection) (support : MutationExecution.Refines impl) :
    FreshCore.table.bind (fun t => execute impl t inputs) = some reports := by
  have keys : ∀ x ∈ inputs, keyOK x.key := by
    unfold keyOK
    decide +kernel
  exact (begin_table (fun t => execute impl t inputs)).trans
    ((same impl support initial inputs initial_sound keys).trans confirmed)

theorem totals :
    inputs.length = 35 ∧ reports.length = 35 ∧
    (reports.filter Report.error).length = 5 ∧
    reports.flatMap Report.requests = [48,48,48,48,48,48,96,96,192,192,384,384] ∧
    r35.buckets = ⟨[], [], [], []⟩ ∧ r35.capacity = ⟨1,8,1,1⟩ := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``roundtrip
  checkNativeProofAxioms ``follow
  checkNativeProofAxioms ``confirmed
  checkNativeProofAxioms ``direct
  checkNativeProofAxioms ``same
  checkNativeProofAxioms ``replay_selected
  checkNativeProofAxioms ``totals

end NativeProof.TableReplay
