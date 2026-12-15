import PayloadEdits
import PayloadPool

/-!
The live prefix of each bucket determines exactly which descriptors
the destructor visits. Reads use only those allocations, so releasing
discarded or displaced owners cannot invalidate the next search.
-/
namespace NativeProof.PayloadRead
open ByteReserve (Block)
open GetAllocation (Bytes)
open SearchRead (Chain)
open GrowHeap (Heap)
open BucketLayout (pair)
open BucketHeap (Encoding)
open TableArena (Blocks Covers)
open HistoryTable (TableState keyOK)
open PayloadC (Raw)
open PayloadPool (Owns)
open TableABI (Stored)

def slots (b : Block) : List Raw :=
  (PayloadEdits.entries b).flatMap (fun e => [e.1, e.2])

def inventory (bs : Blocks) : List Raw :=
  (DropC.indices DropC.program).flatMap (fun i => slots (bs i))

def release : DropC.Event → List Raw
  | .fields a v => [a, v]
  | .free _ _ => []

private theorem callbacks (b : Block) : (TableDrop.fields b).flatMap release = slots b := by
  rw [PayloadEdits.events, List.flatMap_map]
  rfl

theorem cleanup (bs : Blocks) : (TableDrop.trace bs).flatMap release = inventory bs := by
  have bucket (b : Block) : (TableDrop.events b).flatMap release = slots b := by
    rw [TableDrop.events, List.flatMap_append, callbacks]
    cases GrowHeap.live b <;> simp [release]
  unfold TableDrop.trace inventory
  induction DropC.indices DropC.program with
  | nil => rfl
  | cons i is ih => rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_append, bucket, ih]

variable {bank pool h : Heap} {bs : Blocks} {t : TableState} {ds : List Raw}

-- Induct over a prefix of the live chain. The suffix includes unused
-- capacity and need not decode. Only the reached field pair is read.
private theorem reencode (live : Owns bank pool (inventory bs ++ ds)) (i : Fin 4)
    {xs : Chain} {raw : Raw} (view : Encoding (pair (Stored bank)) xs raw)
    (tail : Raw) (bytes : (bs i).bytes = raw ++ tail) (room : xs.length * 48 ≤ (bs i).len) :
    Encoding (pair (TableBytes.represents (TableABI.read pool))) xs raw := by
  induction view generalizing tail with
  | empty => exact .empty
  | @push ys data e part initial encoded width ih =>
    obtain ⟨a, v, rfl, ka, vb, key, value⟩ := encoded
    have start := BucketLayout.extent initial
    rw [List.length_append, List.length_singleton] at room
    have suffix : (bs i).bytes.drop (ys.length * 48) = a ++ v ++ tail := by
      rw [bytes, List.append_assoc, List.drop_left' start]
    have index : ys.length ∈ List.range ((bs i).len / 48) := by
      rw [List.mem_range]
      omega
    have reached : DropC.Event.fields a v ∈ TableDrop.fields (bs i) := by
      refine List.mem_map.mpr ⟨_, index, ?_⟩
      simp only [DropC.entry, suffix, List.append_assoc, List.take_left' ka, List.drop_left' ka,
        List.take_left' vb, Bool.false_eq_true, ↓reduceIte]
    have fields (d : Raw) (mem : d ∈ [a, v]) : d ∈ inventory bs ++ ds := by
      have visited : ∀ j : Fin 4, j ∈ DropC.indices DropC.program := by decide
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, visited i, ?_⟩)
      rw [← callbacks]
      exact List.mem_flatMap.mpr ⟨_, reached, mem⟩
    have readKey := PayloadPool.current live (fields a (by simp)) key
    have readValue := PayloadPool.current live (fields v (by simp)) value
    have first := ih (a ++ v ++ tail) (by rw [bytes, List.append_assoc]) (by omega)
    exact .push first ⟨a, v, rfl, ka, vb, (TableABI.decodes readKey).1,
      (TableABI.decodes readValue).1⟩ width

theorem covers (ok : Covers (pair (Stored bank)) h bs t)
    (live : Owns bank pool (inventory bs ++ ds)) :
    Covers (pair (TableBytes.represents (TableABI.read pool))) h bs t := by
  refine ⟨?_, ok.separate⟩
  intro i
  have old := ok.stored i
  exact ⟨old.valid, old.owned, old.extent, old.used,
    reencode live i old.contents ((bs i).bytes.drop (bs i).len) (List.take_append_drop ..).symm
      (Nat.le_of_eq old.used.symm)⟩

theorem recover (ok : Covers (pair (Stored bank)) h bs t)
    (live : Owns bank pool (inventory bs ++ ds)) (i : Fin 4) :
    TableBytes.load (TableABI.read pool) h (bs i) = some (t.buckets i) :=
  TableBytes.recover (covers ok live) i

theorem same (ok : Covers (pair (Stored bank)) h bs t)
    (live : Owns bank pool (inventory bs ++ ds))
    (k : Bytes) (v : Option Bytes) (d : TableHeap.Data) (a : Option Nat) (valid : keyOK k) :
    TableBytes.step (TableABI.read pool) h bs k v d a = TableHeap.step h bs t k v d a :=
  TableBytes.same (covers ok live) k v d a valid

run_cmd do
  checkNativeProofAxioms ``cleanup
  checkNativeProofAxioms ``covers
  checkNativeProofAxioms ``recover
  checkNativeProofAxioms ``same

end NativeProof.PayloadRead
