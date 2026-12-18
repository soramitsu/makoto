import LocalCHashQuery
import LocalCBucketEnd

/-!
Chain *c = &owners[slot] reads the computed slot, then stores a pointer.
There is no access to the owner array until the subsequent CHECK.
-/
namespace NativeProof.LocalCHash
open LocalCFrame (Memory Visible window inside)
open LocalCEvaluation (Eval Inserts Policy Files)
open LocalCImages (Code scalar)
open LocalCMove (Public Readable Writable)
open LocalCTest (word)
open LocalCStored (Address)
open LocalCBucketEnd (Owners owner selection)

structure Storage where
  owners : Nat
  current : Nat
  table : Nat
  before : Nat

def ownerInit (v : Visible) (s : Slots) (l : Storage) :=
  load v s.slot 8 fun i =>
    if i < 4 then perform v (write l.current (owner l.owners i)) fun _ => .done ()
    else .stop

def Same (m t : Memory) (a n : Nat) := ∀ j, j < n → t (a+j) = m (a+j)

def Apart (s : Slots) (l : Storage) (a n : Nat) :=
  Outside s a n ∧ Separate l.current a n

structure Place (v : Visible) (m : Memory) (s : Slots) (l : Storage) : Prop where
  array : Owners l.owners
  address : Address l.current
  visible : Public v l.current 8
  writable : Writable m l.current 8
  separate : Outside s l.current 8

variable {v : Visible} {m u t : Memory} {a n i : Nat} {s : Slots} {l : Storage}

theorem Stable.range (st : Stable s m u) (out : Outside s a n) : Same m u a n := by
  intro j bound
  unfold Outside Separate at out
  apply st <;> simp only [inside] <;> omega

theorem across (st : Stable s m u) (store : unchanged l.current u t) (out : Apart s l a n) :
    Same m t a n := by
  intro j bound
  have disjoint := out.2
  unfold Separate at disjoint
  exact (store _ (by simp only [inside]; omega)).trans (st.range out.1 j bound)

theorem Same.writable (same : Same m t a n) (live : Writable m a n) : Writable t a n := by
  intro j hj
  rw [same j hj]
  exact live _ hj

theorem Same.readable (same : Same m t a n) (live : Readable m a n) : Readable t a n := by
  intro j hj
  rw [same j hj]
  exact live _ hj

theorem Same.image (same : Same m t a n) : window t ⟨a,n⟩ = window m ⟨a,n⟩ := by
  apply List.ext_getElem
  · simp [window]
  · intro j _ bound
    simp [window] at bound ⊢
    exact same j bound

theorem Same.wordAt (same : Same m t a n) (v : Visible) :
    word v t a n = word v m a n := by simp only [word, LocalCTest.bytes, same.image]

theorem Same.field (same : Same m t a 24) (off : Nat) (bound : off+8 ≤ 24) :
    scalar t (a+off) 8 = scalar m (a+off) 8 := by
  have sub : Same m t (a+off) 8 := by
    intro j hj
    rw [Nat.add_assoc]
    exact same (off+j) (by omega)
  simp only [scalar, sub.image]

theorem ownerInserts : Inserts v (ownerInit v s l) (ownerInit v s l) := by
  apply loadInserts
  intro i
  split
  · exact performInserts (fun _ => .done)
  · exact .stop

theorem ownerEval (p : Policy) (place : Place v m s l)
    (st : Stable s m u) (slot : word v u s.slot 8 = some i) (index : i < 4) :
    ∃ t es, (∀ f, Eval p (ownerInit v s l) u f () t f es) ∧
      es.length = 2 ∧ unchanged l.current u t ∧
      word v t s.slot 8 = some i ∧ word v t l.current 8 = some (owner l.owners i) := by
  have bound := (selection place.array index).2.2.2
  have space := (st.range place.separate).writable place.writable
  obtain ⟨t,e,store⟩ := assign place.visible space (x := owner l.owners i) (by omega)
  have apart : Separate l.current s.slot 8 := by
    have sep := place.separate.2
    unfold Separate at *
    omega
  refine ⟨t,[readEvent u s.slot 8, .access (write l.current (owner l.owners i)) e],?_,rfl,
    store.same,stableWord store.same apart slot,store.written⟩
  intro f
  apply loadEval slot
  rw [if_pos index]
  exact storeEval store .done

run_cmd do
  checkNativeProofAxioms ``Stable.range
  checkNativeProofAxioms ``across
  checkNativeProofAxioms ``Same.writable
  checkNativeProofAxioms ``Same.readable
  checkNativeProofAxioms ``Same.image
  checkNativeProofAxioms ``Same.wordAt
  checkNativeProofAxioms ``Same.field
  checkNativeProofAxioms ``ownerInserts
  checkNativeProofAxioms ``ownerEval

end NativeProof.LocalCHash
