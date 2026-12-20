import LocalCCleanupFacts

/-!
Reconstruct the by-value pair used at the entrance to the generated
drop. The destination is the retired constructor scratch range.
Its two vector headers are decoded from the copy. The slots, live
payloads, event count and drop count survive the parameter binding.
-/
namespace NativeProof.LocalCCleanup
open LocalCFrame (Visible Memory Byte Cell window inside)
open LocalCPrepare (Run Static Same Object block heap used count address putRun mapped)
open LocalCMove (Readable)
open LocalCTest (word)
open LocalCAppend (Denied)
open LocalCDispatch (pair image copied separate)
open LocalCInput (descriptor put Write)
open LocalCEvaluation (Policy)

attribute [local irreducible] LocalCImages.scalar LocalCDecision.data

variable {v : Visible} {m s u : Memory} {key val bs : List Byte} {a i : Nat}

private theorem addressBound (idx : i < 2) (bs : List Byte) : address i bs < 2^64 := by
  unfold address heap
  split <;> omega

theorem vectorRead (s : Static v m) (bound : a+24 ≤ 8192) (idx : i < 2)
    (size : bs.length ≤ 8) (data : window m ⟨a,(descriptor (address i bs) bs.length).length⟩ =
      (descriptor (address i bs) bs.length).map Cell.byte) : Vector v m a i bs := by
  have len : bs.length < 2^64 := Nat.lt_of_le_of_lt size (by decide)
  have w : Write m m a (descriptor (address i bs) bs.length) := ⟨data,fun _ _ => rfl⟩
  obtain ⟨live,fields⟩ := w.header (addressBound idx bs) len
  obtain ⟨p,_,c⟩ := LocalCCandidate.words live
  have pub := s.pub (a := a) (n := 8) (by omega)
  have endPub := s.pub (a := a+16) (n := 8) (by omega)
  exact ⟨live,(LocalCAggregate.publicWord pub p).trans
    (congrArg some (congrArg LocalCCandidate.Fields.ptr fields)),
    (LocalCAggregate.publicWord endPub c).trans
    (congrArg some (congrArg LocalCCandidate.Fields.cap fields)),size⟩

def bindPair (v : Visible) (key val : List Byte) := put v 4096 (pair key val)

theorem actual (fail : Denied v s m key val) :
    pair key val = image m 24 ++ image m 7008 :=
  by rw [copied fail.left,copied fail.right,pair]

private def Kept (m u : Memory) := ∀ j, j < 4096 ∨ 4144 ≤ j → u j = m j

private theorem Kept.range (h : Kept m u) {b n : Nat} (ok : b+n ≤ 4096 ∨ 4144 ≤ b) :
    Same m u b n :=
  fun _ _ => h _ (by omega)

private theorem Kept.blockAt (h : Kept m u) (idx : i < 2) {n : Nat} (lim : n ≤ 36) :
    Same m u (block i) n := h.range (by unfold block; omega)

private theorem Kept.slot (h : Kept m u) (obj : Object v m i a bs)
    (idx : i < 2) (ne : bs ≠ []) : Slot v u i i bs.length := by
  have reg := (obj.reg ne).keep (h.blockAt idx (by decide))
  have mem := obj.bytes
  rw [address,if_neg ne] at mem
  have same : Same m u (heap i) bs.length := h.range (by unfold heap; omega)
  exact ⟨reg.pointer,reg.size,reg.identity,same.live mem⟩

private theorem Kept.state (h : Kept m u) (env : Static v u) (fail : Denied v s m key val)
    (row : word v m 6960 8 = some 1) (empty : word v m 6984 8 = some 0)
    (ready : ∀ j, j < count key val → Readable m (block j) 36) :
    State v u (count key val) 0 := by
  refine ⟨env,fail.toArguments.bound,Nat.zero_le _,(h.range (by decide)).wordAt row,
    (h.range (by decide)).wordAt fail.active,(h.range (by decide)).wordAt fail.counts.live,
    (h.range (by decide)).wordAt fail.counts.serial,(h.range (by decide)).wordAt empty,
    (h.range (by decide)).wordAt fail.counts.tick,?_⟩
  intro j hj
  have idx : j < 2 := Nat.lt_of_lt_of_le hj fail.toArguments.bound
  exact (h.blockAt idx (by decide)).live (ready j hj)

private theorem copyImage (env : Static v u) (left : key.length ≤ 8) (right : val.length ≤ 8)
    (w : Write m u 4096 (pair key val)) :
    Readable u 4096 48 ∧ Vector v u 4096 0 key ∧ Vector v u 4120 (used 0 key) val := by
  have bytes := w.image
  rw [pair] at bytes
  obtain ⟨k,r⟩ := separate (a := 4096) (t := u)
    (xs := descriptor (address 0 key) key.length)
    (ys := descriptor (address (used 0 key) val) val.length) bytes
  rw [LocalCInput.width (address 0 key) key.length] at r
  have both := w.live
  rw [LocalCDispatch.width] at both
  have idx : used 0 key < 2 := by unfold used; split <;> decide
  exact ⟨both,vectorRead (a := 4096) (i := 0) (bs := key) env (by decide) (by decide) left k,
    vectorRead (a := 4120) (bs := val) env (by decide) idx right r⟩

private theorem keepImage (w : Write m u 4096 (pair key val)) : Kept m u := by
  intro j hj
  apply w.frame
  simp only [inside,LocalCDispatch.width]
  omega

theorem start (p : Policy) (fail : Denied v s m key val)
    (row : word v m 6960 8 = some 1) (empty : word v m 6984 8 = some 0)
    (ready : ∀ j, j < count key val → Readable m (block j) 36) :
    ∃ u, Run v p (bindPair v key val) m u ∧ Start v u key val ∧
      ∀ j, j < 4096 ∨ 4144 ≤ j → u j = m j := by
  obtain ⟨u,run,w⟩ := putRun p fail.counts.s 4096 (pair key val)
    (by rw [LocalCDispatch.width]; decide)
  have kept := keepImage w
  have env := fail.counts.s.after (mapped w)
  have idx : used 0 key < 2 := by unfold used; split <;> decide
  obtain ⟨both,left,right⟩ := copyImage env fail.left.limit fail.right.limit w
  exact ⟨u,run,⟨kept.state env fail row empty ready,both,left,right,
    kept.slot fail.left (by decide),kept.slot fail.right idx⟩,kept⟩

run_cmd do
  checkNativeProofAxioms ``vectorRead
  checkNativeProofAxioms ``actual
  checkNativeProofAxioms ``start

end NativeProof.LocalCCleanup
