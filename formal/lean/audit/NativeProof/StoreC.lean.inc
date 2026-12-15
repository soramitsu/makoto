import TableC
import FreshC

/-!
Use the C constructors and mutation path in the existing store interpreter.
The outer put, delete and undo bodies still use the Core projections.
-/
namespace NativeProof.StoreC
open HistoryTable HistoryRun HistorySequences HistoryOwnership HistoryReplay HistoryGranted
open HistoryCapacity HistoryRenaming StoreCalls
open ObservedHistory ObservedOwnership CleanReplay

def methods : Methods := { StoreReplay.methods with mutate := TableC.invoke }

theorem agrees : StoreCalls.Agrees methods :=
  ⟨CloneCore.converted, CloneCore.cloned, ByteLoop.control, TableC.agrees⟩

theorem histories (s : State) (l : Ledger) (xs : Attempts)
    (good : Good s) (bounds : ReachableBounds s) (owned : Balanced l s.stack)
    (keys : legal xs) (sizes : xs.all (fun x => admissible x.1) = true) :
    StoreCalls.run methods s l xs = StoreCalls.run StoreReplay.methods s l xs := by
  rw [StoreCalls.histories agrees _ _ _ good bounds owned keys sizes,
      StoreCalls.histories StoreReplay.agree _ _ _ good bounds owned keys sizes]

def execute (xs : Attempts) := FreshC.store.bind (fun s => StoreCalls.run methods s zero xs)

theorem same (xs : Attempts) (keys : legal xs)
    (sizes : xs.all (fun x => admissible x.1) = true) :
    execute xs = StoreReplay.execute xs := by
  rw [execute, FreshC.store_eq, StoreReplay.initialized]
  exact histories start zero xs start_good start_bounds initial_balance keys sizes

private theorem retained (xs : Attempts) (rs : List Reply) (p : Command → Prop)
    (ok : ∀ x ∈ xs, p x.1) : ∀ x ∈ reset (kept xs rs), p x.1 := by
  induction xs generalizing rs with
  | nil => simp [kept, reset]
  | cons x xs ih =>
    cases rs with
    | nil => simp [kept, reset]
    | cons r rs =>
      have tail := ih rs (fun y hy => ok _ (List.mem_cons_of_mem _ hy))
      rw [kept]
      split
      · exact tail
      · rw [reset, List.map_cons, List.forall_mem_cons]
        exact ⟨ok x (List.mem_cons_self ..), tail⟩

theorem from_empty (xs : Attempts) (keys : legal xs)
    (sizes : xs.all (fun x => admissible x.1) = true) :
    ∃ last ledger rs requests clean lost rename,
      execute xs = some (last, ledger, rs, requests) ∧
      budgets start xs = some requests ∧
      replay (model start) ((kept xs rs).map Prod.fst) = (model last, answers rs) ∧
      execute (reset (kept xs rs)) =
        some (last, clean, answers rs, successful rs requests) ∧
      omitted start zero [] xs = some lost ∧ Matches 0 ledger clean lost rename ∧
      (ids ledger ++ ledger.released).Nodup ∧ (ids clean ++ clean.released).Nodup := by
  obtain ⟨last, ledger, rs, requests, clean, lost, rename, ran, cost, view, again, rest⟩ :=
    StoreReplay.from_empty xs keys sizes
  have good := retained xs rs allowed keys
  have fit := retained xs rs (fun c => admissible c = true) (List.all_eq_true.mp sizes)
  refine ⟨last, ledger, rs, requests, clean, lost, rename, ?_, cost, view, ?_, rest⟩
  · rw [same xs keys sizes, ran]
  · rw [same _ good (List.all_eq_true.mpr fit), again]

theorem observed :
    execute inputs = some (unpack s83, l83, results, requests) ∧
    execute cleanInputs = some (unpack s83, c23, cleanReplies, cleanRequests) := by
  rw [same inputs confirmed.inputs (by decide +kernel),
      same cleanInputs cleanConfirmed.inputs (by decide +kernel)]
  exact StoreReplay.observed

theorem direct (xs : List TableReplay.Input) (keys : ∀ x ∈ xs, keyOK x.key) :
    FreshC.table.bind (fun t => TableC.run t xs) = TableReplay.replay initial xs := by
  rw [FreshC.table_eq]
  exact TableC.histories initial xs initial_sound keys

theorem table_observed :
    FreshC.table.bind (fun t => TableC.run t TableReplay.inputs) = some TableReplay.reports :=
  (direct TableReplay.inputs (by unfold keyOK; decide +kernel)).trans TableReplay.confirmed

run_cmd do
  checkNativeProofAxioms ``agrees
  checkNativeProofAxioms ``histories
  checkNativeProofAxioms ``same
  checkNativeProofAxioms ``from_empty
  checkNativeProofAxioms ``observed
  checkNativeProofAxioms ``direct
  checkNativeProofAxioms ``table_observed

end NativeProof.StoreC
