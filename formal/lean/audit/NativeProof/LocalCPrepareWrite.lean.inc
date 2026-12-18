import LocalCPrepare
import LocalCInputHeader

/-!
The fields of a new Block and the event recorder come from the same
bytes used by input and find. A Block assignment writes its named
fields through claimed. Its four tail padding bytes are never used.
-/
namespace NativeProof.LocalCPrepare
open LocalCFrame (Memory Visible Byte Cell inside window)
open LocalCEvaluation (Policy Inserts)
open LocalCImages (Code)
open LocalCMove (Writable Readable Public)
open LocalCInput (put Write)
open LocalCHash (load encode perform)
open LocalCTest (word)
open LocalCLookupIO (seq)

variable {m u t : Memory} {v : Visible} {a d n i ptr x : Nat} {bs : List Byte}

theorem readableSpace (live : Readable m a n) : Writable m a n := by
  intro j hj
  obtain ⟨b,got⟩ := live j hj
  simp [got]

theorem mapped (w : Write m u a bs) : Mapped m u :=
  Mapped.ofRange (readableSpace w.live) w.frame

theorem putRun (p : Policy) (s : Static v m) (a : Nat) (bs : List Byte)
    (bound : a+bs.length ≤ 8192) : ∃ u, Run v p (put v a bs) m u ∧ Write m u a bs := by
  obtain ⟨u,⟨es,ran,_⟩,w⟩ := LocalCInput.store p (bs := bs) (s.pub (a := a) (by omega)) (s.space bound)
  exact ⟨u,⟨LocalCInput.putInserts ..,es,ran⟩,w⟩

def block (i : Nat) := 896 + 40*i
def heap (i : Nat) := 8192 + 8*i
def event (i : Nat) := 4400 + 32*i
def image (ptr n id : Nat) := encode ptr ++ encode n ++ encode id ++ List.replicate 12 (0 : Byte)

theorem size (ptr n id : Nat) : (image ptr n id).length = 36 := by
  simp [image,LocalCHash.encodeSize]

structure Registered (v : Visible) (m : Memory) (i n : Nat) : Prop where
  pointer : word v m (block i) 8 = some (heap i)
  size : word v m (block i+8) 8 = some n
  identity : word v m (block i+16) 8 = some (i+1)

theorem Registered.keep (h : Registered v m i n) (same : Same m u (block i) 24) :
    Registered v u i n := by
  have atOff (off : Nat) (bound : off+8 ≤ 24) : Same m u (block i+off) 8 := by
    intro j hj
    rw [Nat.add_assoc]
    exact same (off+j) (by omega)
  exact ⟨(atOff 0 (by decide)).wordAt h.pointer, (atOff 8 (by decide)).wordAt h.size,
    (atOff 16 (by decide)).wordAt h.identity⟩

theorem registered (s : Static v m) (idx : i < 2) (limit : n ≤ 8)
    (w : Write m u (block i) (image (heap i) n (i+1))) :
    Registered v u i n := by
  have addr : block i + 36 ≤ 8192 := by unfold block; omega
  have small : heap i < 2^64 := by unfold heap; omega
  have field (off y : Nat) (width : off+8 ≤ 36) (bound : y < 2^64)
      (part : (((image (heap i) n (i+1)).drop off).take 8) = encode y) :
      word v u (block i+off) 8 = some y := by
    have got := w.field off (by rw [size]; exact width)
    rw [part,LocalCHash.decoded bound] at got
    have live : Readable u (block i+off) 8 := by
      intro j hj
      rw [Nat.add_assoc]
      exact w.live (off+j) (by rw [size]; omega)
    rw [LocalCAggregate.publicWord (s.pub (by omega)) live, got]
  exact ⟨field 0 _ (by decide) small rfl,field 8 _ (by decide) (by omega) rfl,
    field 16 _ (by decide) (by omega) rfl⟩

def reserve (v : Visible) (a n : Nat) : Code :=
  perform v (.allocate a n) fun _ =>
    perform v (LocalCCalloc.clear a n) fun _ => .done ()

theorem reserveInserts (v : Visible) (a n : Nat) : Inserts v (reserve v a n) (reserve v a n) :=
  LocalCHash.performInserts fun _ => LocalCHash.performInserts fun _ => .done

theorem reserveRun (p : Policy) (g : LocalCCalloc.Grant v m a n) :
    Run v p (reserve v a n) m (LocalCCalloc.granted m a n) ∧
    Writable (LocalCCalloc.granted m a n) a n ∧
    Mapped m (LocalCCalloc.granted m a n) := by
  obtain ⟨granted,cleared,zero,same⟩ := LocalCCalloc.calloc g
  have visible : LocalCFrame.covered v ⟨a,n⟩ true = true := (Bool.and_eq_true_iff.mp (LocalCLookupIO.publicLoad g.exposed)).1
  have space : Writable (LocalCCalloc.granted m a n) a n := by
    intro j hj
    simp [zero j hj]
  refine ⟨⟨reserveInserts .., ?_⟩, space, Mapped.ofRange space ?_⟩
  · have alloc : LocalCFrame.permit v .program (.allocate a n) = true :=
      Bool.and_eq_true_iff.mpr ⟨rfl,visible⟩
    have store : LocalCFrame.permit v .program (LocalCCalloc.clear a n) = true := by
      simp only [LocalCFrame.permit,LocalCFrame.target,LocalCFrame.source,
        LocalCCalloc.clear,List.length_replicate,visible]
      rfl
    simp only [reserve,perform,alloc,store,if_true]
    exact ⟨_,fun _ => .access granted (.access cleared .done)⟩
  · intro j out
    apply same
    change ¬(a ≤ j ∧ j < a+n) at out
    omega

run_cmd do
  checkNativeProofAxioms ``readableSpace
  checkNativeProofAxioms ``mapped
  checkNativeProofAxioms ``putRun
  checkNativeProofAxioms ``size
  checkNativeProofAxioms ``Registered.keep
  checkNativeProofAxioms ``registered
  checkNativeProofAxioms ``reserveInserts
  checkNativeProofAxioms ``reserveRun

end NativeProof.LocalCPrepare
