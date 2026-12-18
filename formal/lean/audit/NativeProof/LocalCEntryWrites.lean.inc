import LocalCEntryFrame
import LocalCEntryZero
import LocalCPrepareWrite

/-!
Project the writes of a successful first append. These operations
start with already evaluated scalar and aggregate operands. Growth
sets cap before its return value is assigned to ptr. The harness
assigns the owner id before its cap. The two increments return
different values, even though both leave length one.
-/
namespace NativeProof.LocalCEntry
open LocalCFrame (Memory Visible Byte inside)
open LocalCImages (Code)
open LocalCMove (Readable Public Writable)
open LocalCPrepare (Run Static Same Mapped Updated assign assigned bump bumped mapped)
open LocalCInput (Write put)
open LocalCEvaluation (Policy)
open LocalCTableInit (Zero zeroReadable)
open LocalCTest (word)
open LocalCLookupIO (seq)
open LocalCCandidate (metadata)
open LocalCBucketEnd (initializedWord)

structure Words (v : Visible) (m : Memory) (a h len : Nat) : Prop where
  head : word v m a 8 = some h
  length : word v m (a+8) 8 = some len
  capacity : word v m (a+16) 8 = some 1

structure Stamp (v : Visible) (m u : Memory) (a h : Nat) : Prop where
  words : Words v u a h 0
  map : Mapped m u
  frame : ∀ j, ¬inside ⟨a,24⟩ j → u j = m j

def start (v : Visible) (a h : Nat) (owner : Bool) : Code :=
  let first := assign v a h
  let capacity := assign v (a+16) 1
  if owner then seq first capacity else seq capacity first

def increase (v : Visible) (a : Nat) (post : Bool) : Code :=
  bump v (a+8) post (fun _ => .done ())

variable {v : Visible} {m u t : Memory} {a h len n d : Nat} {bs : List Byte}

theorem Words.live (w : Words v m a h len) : Readable m a 24 := by
  intro j hj
  by_cases lo : j < 8
  · exact (initializedWord w.head).1 j lo
  by_cases mid : j < 16
  · rw [show a+j = a+8+(j-8) by omega]
    exact (initializedWord w.length).1 _ (by omega)
  rw [show a+j = a+16+(j-16) by omega]
  exact (initializedWord w.capacity).1 _ (by omega)

theorem Words.fields (w : Words v m a h len) : metadata m a = ⟨h,len,1⟩ := by
  unfold metadata
  rw [(initializedWord w.head).2, (initializedWord w.length).2, (initializedWord w.capacity).2]

theorem Words.after (w : Words v m a h len) (same : Same m u a 24) :
    Words v u a h len := by
  have field (off : Nat) (bound : off+8 ≤ 24) : Same m u (a+off) 8 := by
    intro j hj
    rw [Nat.add_assoc]
    exact same _ (by omega)
  exact ⟨(field 0 (by decide)).wordAt w.head, (field 8 (by decide)).wordAt w.length,
    (field 16 (by decide)).wordAt w.capacity⟩

theorem started (p : Policy) (s : Static v m) (addr : a+24 ≤ 8192)
    (small : h < 2^64) (empty : Zero m a 24) (owner : Bool) :
    ∃ u, Run v p (start v a h owner) m u ∧ Stamp v m u a h := by
  have zero : Zero m (a+8) 8 := zeroPart empty (by omega) (by omega)
  have initial : word v m (a+8) 8 = some 0 :=
    (LocalCAggregate.publicWord (s.pub (by omega)) (zeroReadable zero)).trans
      (congrArg some (zeroScalar zero))
  cases owner
  · obtain ⟨t,first,cap⟩ := assigned (a := a+16) (x := 1) p s (by omega) (by decide)
    obtain ⟨u,last,ptr⟩ := assigned (a := a) p (s.after cap.map) (by omega) small
    refine ⟨u,first.thenDo last,⟨ptr.got,
      (ptr.keep (by omega)).wordAt ((cap.keep (by omega)).wordAt initial),
      (ptr.keep (by omega)).wordAt cap.got⟩, cap.map.trans ptr.map, ?_⟩
    intro j hj
    simp only [inside] at hj
    exact (ptr.frame j (by simp only [inside]; omega)).trans
      (cap.frame j (by simp only [inside]; omega))
  · obtain ⟨t,first,ptr⟩ := assigned (a := a) p s (by omega) small
    obtain ⟨u,last,cap⟩ := assigned (a := a+16) (x := 1) p (s.after ptr.map) (by omega) (by decide)
    refine ⟨u,first.thenDo last,⟨(cap.keep (by omega)).wordAt ptr.got,
      (cap.keep (by omega)).wordAt ((ptr.keep (by omega)).wordAt initial), cap.got⟩,
      ptr.map.trans cap.map, ?_⟩
    intro j hj
    simp only [inside] at hj
    exact (cap.frame j (by simp only [inside]; omega)).trans
      (ptr.frame j (by simp only [inside]; omega))

theorem advanced (p : Policy) (w : Words v m a h 0) (post : Bool) :
    ∃ u, Run v p (increase v a post) m u ∧ Words v u a h 1 ∧ Updated v m u (a+8) 1 := by
  obtain ⟨u,update,run⟩ := bumped p w.length (by decide) post
  exact ⟨u,run (k := fun _ => .done ()) (fun _ => .done) Run.skip,
    ⟨(update.keep (by omega)).wordAt w.head,update.got,
      (update.keep (by omega)).wordAt w.capacity⟩,update⟩

theorem placed (p : Policy) (pub : Public v d bs.length) (free : Writable m d bs.length) :
    ∃ u, Run v p (put v d bs) m u ∧ Write m u d bs := by
  obtain ⟨u,⟨es,run,_⟩,written⟩ := LocalCInput.store p pub free
  exact ⟨u,⟨LocalCInput.putInserts ..,es,run⟩,written⟩

run_cmd do
  checkNativeProofAxioms ``Words.live
  checkNativeProofAxioms ``Words.fields
  checkNativeProofAxioms ``Words.after
  checkNativeProofAxioms ``started
  checkNativeProofAxioms ``advanced
  checkNativeProofAxioms ``placed

end NativeProof.LocalCEntry
