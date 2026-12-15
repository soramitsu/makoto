import BucketLayout

/-!
Four bucket allocations share one byte heap. Live blocks must have
distinct names. The frame condition protects all names except the old bucket
and the offered fresh allocation, including all still unused names.
-/
namespace NativeProof.TableArena
open ByteReserve (Block)
open GrowHeap (Heap live)
open BucketHeap (Holds Layout)
open HistoryTable (TableState)

abbrev Blocks := Fin 4 → Block

structure Covers (fits : Layout) (h : Heap) (bs : Blocks) (t : TableState) : Prop where
  stored : ∀ i, Holds fits h (bs i) (t.buckets i) (t.capacity i)
  separate : ∀ i j p, live (bs i) = some p → live (bs j) = some p → i = j

def Stable (h : Heap) (b : Block) (after : Heap) (last : Block) (answer : Option Nat) : Prop :=
  (∀ p, live b ≠ some p → (h p ≠ none ∨ answer ≠ some p) → after p = h p ∧ live last ≠ some p) ∧
  (∀ p, live last ≠ some p → after p ≠ none → after p = h p ∧ live b ≠ some p)

def install (bs : Blocks) (i : Fin 4) (last : Block) : Blocks :=
  fun j => if j = i then last else bs j

def empty : Blocks := fun _ => ⟨none, 0, []⟩

theorem initial (fits : Layout) (h : Heap) : Covers fits h empty HistoryTable.initial := by
  constructor
  · intro i
    exact ⟨by simp [empty, Block.valid], fun ne => (ne rfl).elim, rfl, rfl, .empty⟩
  · intro i j p e
    simp [live, empty] at e

variable {fits : Layout} {h after : Heap} {bs : Blocks} {t out : TableState}

theorem in_heap {i : Fin 4} {p : Nat} (before : Covers fits h bs t)
    (hit : live (bs i) = some p) : h p = some (bs i).bytes := by
  unfold live at hit
  split at hit
  · contradiction
  · rename_i pos
    obtain ⟨q, ptr, src⟩ := (before.stored i).owned pos
    rw [hit, Option.some.injEq] at ptr
    exact ptr.symm ▸ src

theorem update {answer : Option Nat} (before : Covers fits h bs t) (i : Fin 4) (last : Block)
    (changed : Holds fits after last (out.buckets i) (out.capacity i))
    (safe : Stable h (bs i) after last answer)
    (other : ∀ j, j ≠ i → out.buckets j = t.buckets j ∧ out.capacity j = t.capacity j) :
    Covers fits after (install bs i last) out := by
  have kept (j : Fin 4) (ne : j ≠ i) (p : Nat) (hit : live (bs j) = some p) :
      after p = h p ∧ live last ≠ some p :=
    safe.1 p (fun old => ne (before.separate j i p hit old))
      (Or.inl (by rw [in_heap before hit]; simp))
  constructor
  · intro j
    by_cases same : j = i
    · subst j
      simpa [install] using changed
    obtain ⟨chain, cap⟩ := other j same
    rw [chain, cap, install, if_neg same]
    have old := before.stored j
    refine ⟨old.valid, ?_, old.extent, old.used, old.contents⟩
    intro pos
    obtain ⟨p, ptr, src⟩ := old.owned pos
    have hit : live (bs j) = some p := by rw [live, if_neg pos, ptr]
    exact ⟨p, ptr, (kept j same p hit).1.trans src⟩
  · intro j k p a b
    by_cases first : j = i <;> by_cases second : k = i
    · exact first.trans second.symm
    · rw [install, if_pos first] at a
      rw [install, if_neg second] at b
      exact ((kept k second p b).2 a).elim
    · rw [install, if_neg first] at a
      rw [install, if_pos second] at b
      exact ((kept j first p a).2 b).elim
    · rw [install, if_neg first] at a
      rw [install, if_neg second] at b
      exact before.separate _ _ _ a b

theorem unchanged {answer : Option Nat} (h : Heap) (b : Block) : Stable h b h b answer :=
  ⟨fun _ ne _ => ⟨rfl, ne⟩, fun _ ne _ => ⟨rfl, ne⟩⟩

theorem in_place {answer : Option Nat} {b last : Block} (allocated : b.bytes.length ≠ 0)
    (size : last.bytes.length = b.bytes.length) (same : last.ptr = b.ptr) (frame : ∀ q, b.ptr ≠ some q → after q = h q) :
    Stable h b after last answer := by
  have old : live b = b.ptr := if_neg allocated
  have new : live last = b.ptr := by rw [live, size, if_neg allocated, same]
  unfold Stable
  rw [old, new]
  exact ⟨fun p ne _ => ⟨frame p ne, ne⟩, fun p ne _ => ⟨frame p ne, ne⟩⟩

-- On growth success a nonempty bucket either retained its live storage
-- or received a previously unused name. A sentinel grants no ownership.
theorem grown {b last : Block} (len cap : Nat) (answer : Option Nat)
    (size : b.bytes.length = cap * 48)
    (fresh : ∀ q, answer = some q → h q = none)
    (same : last.ptr = (GrowC.requested len cap 1 b.ptr answer).ptr)
    (extent : last.bytes.length = (GrowC.requested len cap 1 b.ptr answer).cap * 48)
    (guarded : BucketHeap.Protected h after b (GrowC.requested len cap 1 b.ptr answer))
    (positive : 0 < (GrowC.requested len cap 1 b.ptr answer).cap) :
    Stable h b after last answer := by
  have lastLive : live last = (GrowC.requested len cap 1 b.ptr answer).ptr := by
    rw [live, if_neg (by omega : last.bytes.length ≠ 0), same]
  unfold Stable
  rw [lastLive]
  constructor
  case right =>
    intro p outside used
    have ne : live b ≠ some p := fun old => used (guarded.1 p old outside)
    exact ⟨guarded.2 p ne outside, ne⟩
  intro p other used
  have ne : (GrowC.requested len cap 1 b.ptr answer).ptr ≠ some p := by
    have old (pos : 0 < cap) : b.ptr ≠ some p := by
      rw [live, if_neg (by omega : b.bytes.length ≠ 0)] at other
      exact other
    have new : answer ≠ some p := used.elim (fun occupied eq => occupied (fresh p eq)) id
    have small : 0 < (BitVec.ofNat 64 cap).toNat → 0 < cap := by
      intro nonzero
      cases cap with
      | zero => contradiction
      | succ => omega
    unfold GrowC.requested GrowC.run at positive ⊢
    cases plan : GrowC.plan GrowC.program (BitVec.ofNat 64 len) (BitVec.ofNat 64 cap)
        (BitVec.ofNat 64 1) 48 <;> rw [plan] at positive
    · exact old (small positive)
    · exact old (small positive)
    · cases answer with
      | none => exact old (small positive)
      | some q => exact new
  exact ⟨guarded.2 p other ne, ne⟩

run_cmd do
  checkNativeProofAxioms ``initial
  checkNativeProofAxioms ``in_heap
  checkNativeProofAxioms ``update
  checkNativeProofAxioms ``unchanged
  checkNativeProofAxioms ``in_place
  checkNativeProofAxioms ``grown

end NativeProof.TableArena
