import PayloadRead

/-!
Name payloads by the pointer in a nonzero-capacity descriptor and
bucket buffers by allocation and extent. Interleaved destructor
events consume the same owners as the two separate inventories.
-/
namespace NativeProof.ProvenanceOwners
open TableArena (Blocks Covers)
open PayloadC (Raw)
open DropC (Event indices program)
open ByteReserve (Block)

inductive Owner where
  | payload (p : Nat)
  | bucket (p size : Nat)
  deriving DecidableEq, Repr

def payloads (ds : List Raw) : List Owner := (PayloadPool.names ds).map Owner.payload

def buffer (b : Block) : List Owner :=
  (GrowHeap.live b).toList.map (fun p => Owner.bucket p b.bytes.length)

def buckets (bs : Blocks) : List Owner :=
  (indices program).flatMap (fun i => buffer (bs i))

def live (bs : Blocks) := payloads (PayloadRead.inventory bs) ++ buckets bs

def release : Event → List Owner
  | .fields k v => payloads [k, v]
  | .free p size => [.bucket p size]

def cleanup (bs : Blocks) : List Owner := (TableDrop.trace bs).flatMap release

theorem live_empty : live TableArena.empty = [] := rfl

theorem bucket_mem {bs : Blocks} {p size : Nat} :
    Owner.bucket p size ∈ buckets bs ↔
    ∃ i, GrowHeap.live (bs i) = some p ∧ size = (bs i).bytes.length := by
  have visited : ∀ i : Fin 4, i ∈ indices program := by decide
  constructor
  · intro mem
    obtain ⟨i, _, holds⟩ := List.mem_flatMap.mp mem
    obtain ⟨q, found, eq⟩ := List.mem_map.mp holds
    cases eq
    exact ⟨i, Option.mem_toList.mp found, rfl⟩
  · rintro ⟨i, ptr, rfl⟩
    exact List.mem_flatMap.mpr ⟨i, visited i, List.mem_map.mpr ⟨p, Option.mem_toList.mpr ptr, rfl⟩⟩

theorem payload_disjoint (ds : List Raw) (bs : Blocks) :
    ∀ a ∈ payloads ds, a ∉ buckets bs := by
  intro a ha hb
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨i, _, mem⟩ := List.mem_flatMap.mp hb
  obtain ⟨_, _, eq⟩ := List.mem_map.mp mem
  contradiction

theorem buckets_nodup {fits : BucketHeap.Layout} {h : GrowHeap.Heap} {bs : Blocks}
    {t : HistoryTable.TableState} (ok : Covers fits h bs t) : (buckets bs).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    unfold buffer
    cases GrowHeap.live (bs i) <;> simp
  · have once : (indices program).Nodup := by decide
    apply List.Pairwise.imp _ once
    intro i j ne a ha b hb eq
    obtain ⟨p, pi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨q, qj, rfl⟩ := List.mem_map.mp hb
    obtain ⟨rfl, _⟩ := Owner.bucket.inj eq
    exact ne (ok.separate i j p (Option.mem_toList.mp pi) (Option.mem_toList.mp qj))

run_cmd do
  checkNativeProofAxioms ``live_empty
  checkNativeProofAxioms ``bucket_mem
  checkNativeProofAxioms ``payload_disjoint
  checkNativeProofAxioms ``buckets_nodup

end NativeProof.ProvenanceOwners
