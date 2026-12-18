import LocalCEntryTable

/-!
Transport a populated table through the next input construction.
Only the table array, owners and previously resident key bytes matter.
The caller may freely change other locals and input scratch storage.
-/
namespace NativeProof.LocalCEntry
open LocalCFrame (Byte Memory Visible)
open LocalCMove (Readable)
open LocalCCandidate (metadata)
open LocalCDecision (data)
open LocalCHash (Same bucket)
open LocalCImages (scalar)

def Frame (m u : Memory) :=
  ∀ j, (64 ≤ j ∧ j < 160) ∨ (256 ≤ j ∧ j < 864) ∨ 8208 ≤ j → u j = m j

def External (m : Memory) :=
  ∀ i, i < 4 → ∀ j, j < (image m i).len →
    8208 ≤ address m i j ∧
    ((metadata m (address m i j)).len ≠ 0 → 8208 ≤ (metadata m (address m i j)).ptr)

variable {v : Visible} {m u : Memory} {i j a n insert : Nat} {bs : List Byte}
attribute [local irreducible] LocalCImages.scalar

theorem sameFields (h : Same m u a 24) : metadata u a = metadata m a := by
  unfold metadata
  rw [show scalar u a 8 = scalar m a 8 from h.field 0 (by decide),
    h.field 8 (by decide), h.field 16 (by decide)]

theorem Frame.table (same : Frame m u) (idx : i < 4) : Same m u (cell i) 24 := by
  intro l hl
  apply same
  unfold cell
  omega

theorem Frame.owners (same : Frame m u) (idx : i < 4) : Same m u (chain i) 24 := by
  intro l hl
  apply same
  unfold chain
  omega

theorem Frame.header (same : Frame m u) (idx : i < 4) : image u i = image m i :=
  sameFields (same.table idx)

theorem Frame.addr (same : Frame m u) (idx : i < 4) : address u i j = address m i j := by
  rw [address, same.header idx, address]

theorem Frame.live (same : Frame m u) (heap : n ≠ 0 → 8208 ≤ a) : Same m u a n := by
  intro l hl
  have high := heap (by omega)
  exact same _ (Or.inr (Or.inr (by omega)))

theorem Resident.same (old : Resident v m a) (fields : Same m u a 24)
    (payload : Same m u (metadata m a).ptr (metadata m a).len) :
    Resident v u a ∧ data u a = data m a := by
  have eq := sameFields fields
  refine ⟨⟨old.visible,fields.readable old.live,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [eq]; exact old.length
  · rw [eq]; exact old.exactCap
  · rw [eq]; exact old.heap
  · rw [eq]; exact old.bound
  · rw [eq]; exact old.exposed
  · rw [eq]; exact payload.readable old.content
  · rw [data,eq,payload.image,data]

theorem Bucket.same (b : Bucket v m i) (idx : i < 4) (old : External m) (same : Frame m u) :
    Bucket v u i ∧ ∀ j, j < (image m i).len → data u (address u i j) = data m (address m i j) := by
  have row (j : Nat) (hj : j < (image m i).len) :
      Resident v u (address u i j) ∧ data u (address u i j) = data m (address m i j) := by
    rw [same.addr idx]
    have loc := old i idx j hj
    exact (b.keys j hj).same (same.live (fun _ => loc.1)) (same.live loc.2)
  refine ⟨⟨(same.table idx).readable b.table,(same.owners idx).readable b.owner,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩,fun l hl => (row l hl).2⟩
  · rw [sameFields (same.owners idx),same.header idx]; exact b.length
  · rw [sameFields (same.owners idx),same.header idx]; exact b.capacity
  · rw [same.header idx]; exact b.size
  · rw [same.header idx]; exact b.limit
  · rw [same.header idx]; exact b.heap
  · rw [same.header idx]; exact b.aligned
  · rw [same.header idx]; exact b.endAddr
  · rw [same.header idx]; exact fun l hl => (row l hl).1

theorem preserved (table : All v m) (old : External m) (same : Frame m u) :
    All v u ∧ External u := by
  refine ⟨fun l hl => ((table l hl).same hl old same).1, ?_⟩
  intro l hl r hr
  rw [same.header hl] at hr
  have result := old l hl r hr
  rw [same.addr hl,sameFields (same.live (a := address m l r) (fun _ => result.1))]
  exact result

theorem available (table : All v m) (old : External m) (same : Frame m u)
    (permit : Available m insert bs) : Available u insert bs := by
  have idx := (bucket bs).isLt
  unfold Available
  dsimp only
  rw [same.header idx]
  intro pos full large
  obtain ⟨l,hl,found⟩ := permit pos full large
  exact ⟨l,hl,(((table _ idx).same idx old same).2 l hl).trans found⟩

run_cmd do
  checkNativeProofAxioms ``sameFields
  checkNativeProofAxioms ``Frame.table
  checkNativeProofAxioms ``Frame.owners
  checkNativeProofAxioms ``Frame.header
  checkNativeProofAxioms ``Frame.addr
  checkNativeProofAxioms ``Frame.live
  checkNativeProofAxioms ``Resident.same
  checkNativeProofAxioms ``Bucket.same
  checkNativeProofAxioms ``preserved
  checkNativeProofAxioms ``available

end NativeProof.LocalCEntry
