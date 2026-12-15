import StoreReplay
import TableReplay
import ReplaceC
import EraseMove

/-!
Substitute the projected C descriptor swap and overlapping move at
the calls reached by search. The replacement guard can pick another
entry outside the valid range. The lookup proof supplies the bound
for every use, including the table call inside a successful undo.
-/
namespace NativeProof.SelectedCalls
open HistoryTable HistoryRun HistorySequences HistoryOwnership HistoryReplay
open HistoryCapacity StoreCalls ObservedHistory ObservedOwnership CleanReplay

def selection : MutationExecution.Selection := ⟨ReplaceC.start, EraseMove.start⟩

theorem refines : MutationExecution.Refines selection :=
  ⟨ReplaceC.control, fun xs i bound _ => EraseMove.control xs i bound⟩

def methods : Methods := { StoreReplay.methods with mutate := MutationExecution.invoke selection }

theorem agrees : StoreCalls.Agrees methods :=
  ⟨CloneCore.converted, CloneCore.cloned, ByteLoop.control, MutationExecution.implements selection refines⟩

def execute (xs : Attempts) := FreshCore.store.bind (fun s => StoreCalls.run methods s zero xs)

theorem histories (xs : Attempts) (keys : legal xs)
    (sizes : xs.all (fun x => admissible x.1) = true) :
    execute xs = StoreReplay.execute xs := by
  rw [execute, FreshCore.store_eq, StoreReplay.initialized]
  change StoreCalls.run methods start zero xs = _
  rw [StoreCalls.histories agrees _ _ _ start_good start_bounds initial_balance keys sizes,
      StoreCalls.histories StoreReplay.agree _ _ _ start_good start_bounds initial_balance keys sizes]

theorem observed :
    execute inputs = some (unpack s83, l83, results, requests) ∧
    execute cleanInputs =
      some (unpack s83, c23, cleanReplies, cleanRequests) := by
  rw [histories inputs confirmed.inputs (by decide +kernel),
      histories cleanInputs cleanConfirmed.inputs (by decide +kernel)]
  exact StoreReplay.observed

theorem direct :
    FreshCore.table.bind (fun t => TableReplay.execute selection t TableReplay.inputs) =
      some TableReplay.reports :=
  TableReplay.replay_selected selection refines

run_cmd do
  checkNativeProofAxioms ``refines
  checkNativeProofAxioms ``agrees
  checkNativeProofAxioms ``histories
  checkNativeProofAxioms ``observed
  checkNativeProofAxioms ``direct

end NativeProof.SelectedCalls
