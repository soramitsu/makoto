import PayloadHistory

/-!
Close a history by replaying the field callbacks of the bucket
destructor on the residual payload heap. The two heaps have separate
name spaces. Neither may lose or change an unrelated allocation.
-/
namespace NativeProof.PayloadCleanup
open PayloadHistory (run releases replies)
open PayloadCall (State Valid)
open PayloadRead (inventory)
open PayloadPool (Owns names drain)
open PayloadInput (Ready pending)
open TableHistory (Supply Preserved Bounded)
open TableReplay (Input)
open HistoryTable (keyOK initial initial_sound)
open GrowHeap (Heap live)
open PayloadC (Raw)

def nested (pool : Heap) : List DropC.Event → Option Heap
  | [] => some pool
  | .fields k v :: trace => do
    let p ← PayloadC.drop_key pool k
    let q ← PayloadC.drop p v
    nested q trace
  | .free _ _ :: trace => nested pool trace

theorem nested_eq (pool : Heap) (trace : List DropC.Event) :
    nested pool trace = drain pool (trace.flatMap PayloadRead.release) := by
  induction trace generalizing pool with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | free => exact ih pool
    | fields => simp [nested, PayloadC.key, PayloadRead.release, drain, ih]

def close (s : State) : Option (Heap × Heap × List Raw) := do
  let (h, trace) ← DropC.run DropC.program s.blocks s.buckets
  let pool ← nested s.pool trace
  return (h, pool, trace.flatMap PayloadRead.release)

def start (h bank : Heap) : State := ⟨h, TableArena.empty, bank⟩

def cleared (bank : Heap) (ds : List Raw) : Heap :=
  fun p => if p ∈ names ds then none else bank p

private theorem restore {bank h : Heap} {last : State} {n : Nat} {t : HistoryTable.TableState}
    (good : Valid bank n last t []) (kept : Preserved h TableArena.empty last.buckets last.blocks) :
    DropC.run DropC.program last.blocks last.buckets = some (h, TableDrop.trace last.blocks) := by
  obtain ⟨after, done, gone, frame⟩ := TableDrop.cleanup good.covers
  have eq : after = h := by
    funext p
    by_cases used : h p ≠ none
    · obtain ⟨same, _, outside⟩ := kept.1 p ⟨used, by simp [TableArena.empty, live]⟩
      exact (frame p outside).trans same
    · have absent : h p = none := Decidable.byContradiction used
      by_cases hit : ∃ i, live (last.blocks i) = some p
      · obtain ⟨i, found⟩ := hit
        exact (gone i p found).trans absent.symm
      · have outside := fun i e => hit ⟨i, e⟩
        have empty : last.buckets p = none := Decidable.byContradiction
          (fun active => used (kept.2 p ⟨active, outside⟩).2.1)
        exact (frame p outside).trans (empty.trans absent.symm)
  exact eq ▸ done

theorem from_empty (bank : Heap) (supply : Supply) (xs : List Input)
    (keys : ∀ x ∈ xs, keyOK x.key) (n : Nat) (h : Heap) (bound : Bounded h n)
    (ready : Ready bank supply n xs) (unique : (names (pending supply n xs)).Nodup) :
    ∃ last steps reports,
      run supply n (start h bank) xs = some (last, steps, replies reports) ∧
      TableReplay.replay initial xs = some reports ∧
      PayloadPredict.run supply n initial (fun _ => []) xs reports = some steps ∧
      close last = some (h, cleared bank (pending supply n xs), inventory last.blocks) ∧
      (names (releases steps ++ inventory last.blocks)).Perm (names (pending supply n xs)) ∧
      (names (releases steps ++ inventory last.blocks)).Nodup ∧
      last.pool = cleared bank (releases steps) := by
  have owns : Owns bank bank (pending supply n xs) :=
    ⟨unique, PayloadInput.stored ready, fun _ _ => rfl⟩
  have emptyView : PayloadBalance.view (start h bank).blocks = fun _ => [] := by
    funext i
    apply List.eq_nil_of_length_eq_zero
    exact PayloadEdits.count ((TableArena.initial (BucketLayout.pair (TableABI.Stored bank)) h).stored i)
  have empty : inventory (start h bank).blocks = [] := by
    rw [PayloadBalance.inventory_eq, emptyView, PayloadBalance.flatten, DropC.order]
    rfl
  have valid : Valid bank n (start h bank) initial (pending supply n xs) :=
    ⟨initial_sound, bound, TableArena.initial _ h, by rw [empty, List.nil_append]; exact owns⟩
  obtain ⟨last, steps, out, reports, ran, observed, predicted, good, kept, freed, owners⟩ :=
    PayloadHistory.sequence bank supply xs keys n _ _ valid ready
  rw [empty, List.nil_append] at owners
  rw [emptyView] at predicted
  have perm : (pending supply n xs).Perm (releases steps ++ inventory last.blocks) := owners
  have same : (names (pending supply n xs)).Perm (names (releases steps ++ inventory last.blocks)) :=
    perm.filterMap PayloadC.owner
  have allocated := PayloadPool.permute owns perm
  change drain bank (releases steps) = some last.pool at freed
  refine ⟨last, steps, reports, ran, ?_, predicted, ?_, same.symm, same.nodup unique, ?_⟩
  · rw [← TableC.histories _ _ initial_sound keys, observed]
  · have finish := PayloadPool.finish allocated
    rw [PayloadPool.drain_append, freed, Option.bind_some] at finish
    have eq : drain last.pool (inventory last.blocks) = some (cleared bank (pending supply n xs)) := by
      rw [finish]
      congr 1
      funext p
      by_cases hit : p ∈ names (pending supply n xs)
      · rw [if_pos (same.mem_iff.mp hit), cleared, if_pos hit]
      · rw [if_neg (fun hp => hit (same.mem_iff.mpr hp)), cleared, if_neg hit]
    change Preserved h TableArena.empty last.buckets last.blocks at kept
    simp [close, restore good kept, nested_eq, PayloadRead.cleanup, eq]
  · obtain ⟨mid, done, _, eq⟩ := PayloadPool.consume allocated
    exact (Option.some.inj (freed.symm.trans done)).trans (funext eq)

run_cmd do
  checkNativeProofAxioms ``nested_eq
  checkNativeProofAxioms ``from_empty

end NativeProof.PayloadCleanup
