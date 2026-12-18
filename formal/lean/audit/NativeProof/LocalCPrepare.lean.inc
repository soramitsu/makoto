import LocalCHashBucket
import LocalCCalloc

/-!
Memory facts and straight-line evaluations for the System input path.
A logical address layout reserves the low 8192 bytes for objects and
scratch, and two distinct eight-byte ranges for the first grants.
Unused parts of an allocation are never read. No pointer is reconstructed
by a cast in C. The byte representation is the one checked for this ABI.
-/
namespace NativeProof.LocalCPrepare
open LocalCFrame (Memory Visible Byte Action Effect Cell inside window initialized)
open LocalCEvaluation (Tree Files Eval Policy Inserts)
open LocalCImages (Code)
open LocalCMove (Readable Public Writable)
open LocalCTest (word little)
open LocalCHash (load perform write encode increment Stored)
open LocalCLookupIO (seq)

structure Run (v : Visible) (p : Policy) (q : Code) (m u : Memory) : Prop where
  added : Inserts v q q
  exec : ∃ es, ∀ f, Eval p q m f () u f es

def Same (m u : Memory) (a n : Nat) := ∀ i, i < n → u (a+i) = m (a+i)
def Mapped (m u : Memory) := ∀ i, m i ≠ .freed → u i ≠ .freed

structure Static (v : Visible) (m : Memory) : Prop where
  visible : Public v 0 8208
  writable : Writable m 0 8192

variable {m u t : Memory} {v : Visible} {p : Policy} {a b n x : Nat}
  {q r : Code} {k : Nat → Code}

theorem Run.thenDo (first : Run v p q m u) (last : Run v p r u t) : Run v p (seq q r) m t := by
  obtain ⟨es, left⟩ := first.exec
  obtain ⟨ns, right⟩ := last.exec
  exact ⟨LocalCHash.joinInserts first.added last.added,
    es ++ ns, fun f => LocalCHash.joinEval (left f) (right f)⟩

theorem Run.skip : Run v p (.done ()) m m := ⟨.done, [], fun _ => .done⟩

theorem Run.read (got : word v m a n = some x)
    (added : ∀ y, Inserts v (k y) (k y)) (next : Run v p (k x) m t) :
    Run v p (load v a n k) m t := by
  obtain ⟨es, ran⟩ := next.exec
  exact ⟨LocalCHash.loadInserts added, _, fun f => LocalCHash.loadEval got (ran f)⟩

theorem Same.wordAt (same : Same m u a n) (got : word v m a n = some x) :
    word v u a n = some x := (LocalCHash.Same.wordAt same v).trans got

theorem Same.live (same : Same m u a n) (h : Readable m a n) : Readable u a n :=
  LocalCHash.Same.readable same h

theorem Same.trans (first : Same m u a n) (last : Same u t a n) :
    Same m t a n := fun i h => (last i h).trans (first i h)

theorem Mapped.trans (first : Mapped m u) (last : Mapped u t) :
    Mapped m t := fun i h => last i (first i h)

theorem Mapped.onRange (same : Mapped m u) (space : Writable m a n) : Writable u a n :=
  fun i hi => same _ (space i hi)

theorem Static.after (s : Static v m) (mapped : Mapped m u) : Static v u :=
  ⟨s.visible, mapped.onRange s.writable⟩

theorem Static.pub (s : Static v m) (bound : a+n ≤ 8208) : Public v a n := by
  intro i hi
  simpa only [Nat.zero_add] using s.visible (a+i) (by omega)

theorem Static.space (s : Static v m) (bound : a+n ≤ 8192) : Writable m a n := by
  intro i hi
  simpa only [Nat.zero_add] using s.writable (a+i) (by omega)

theorem Mapped.ofRange (live : Writable u a n)
    (outside : ∀ i, ¬inside ⟨a,n⟩ i → u i = m i) : Mapped m u := by
  intro i h
  by_cases hi : inside ⟨a,n⟩ i
  · change a ≤ i ∧ i < a+n at hi
    simpa only [Nat.add_sub_of_le hi.1] using live (i-a) (by omega)
  rw [outside i hi]
  exact h

structure Updated (v : Visible) (m u : Memory) (a x : Nat) : Prop where
  got : word v u a 8 = some x
  frame : LocalCHash.unchanged a m u

theorem Updated.map (h : Updated v m u a x) : Mapped m u :=
  Mapped.ofRange (LocalCHash.wordWritable h.got) h.frame

theorem Updated.keep (h : Updated v m u a x) (sep : a+8 ≤ b ∨ b+n ≤ a) : Same m u b n := by
  intro i hi
  apply h.frame
  change ¬(a ≤ b+i ∧ b+i < a+8)
  omega

def assign (v : Visible) (a x : Nat) : Code := perform v (write a x) (fun _ => .done ())

theorem assignInserts (v : Visible) (a x : Nat) : Inserts v (assign v a x) (assign v a x) :=
  LocalCHash.performInserts fun _ => .done

theorem assigned (p : Policy) (s : Static v m) (addr : a+8 ≤ 8192) (small : x < 2^64) :
    ∃ u, Run v p (assign v a x) m u ∧ Updated v m u a x := by
  obtain ⟨u,e,w⟩ := LocalCHash.assign (s.pub (a := a) (by omega)) (s.space addr) small
  exact ⟨u, ⟨assignInserts .., _, fun _ => LocalCHash.storeEval w .done⟩, w.written, w.same⟩

-- Both forms store the incremented word. The postfix result is
-- the old representation and the prefix result is the new one.
def bumpOp (a : Nat) (post : Bool) : Action :=
  .update a 8 (fun xs => encode (little xs + 1)) post

def number (e : Effect) := match e.result with
  | .bytes bs => little bs
  | _ => 0

def bump (v : Visible) (a : Nat) (post : Bool) (k : Nat → Code) :=
  perform v (bumpOp a post) fun e => k (number e)

theorem bumpInserts {post : Bool} (next : ∀ y, Inserts v (k y) (k y)) :
    Inserts v (bump v a post k) (bump v a post k) :=
  LocalCHash.performInserts fun _ => next _

theorem increased (h : word v m a 8 = some x) (small : x+1 < 2^64) (post : Bool) :
    ∃ u e, Stored v m a (x+1) (bumpOp a post) u e ∧
      number e = (if post then x else x+1) := by
  have live : (window m ⟨a,8⟩).all initialized = true := by
    unfold word LocalCTest.bytes at h
    split at h
    · exact (Bool.and_eq_true_iff.mp (by assumption)).2
    · cases h
  have writable : (window m ⟨a,8⟩).all (LocalCFrame.writable (bumpOp a post)) = true := by
    apply List.all_eq_true.mpr
    intro cell hc
    have ok := List.all_eq_true.mp live cell hc
    cases cell <;> simp [initialized,LocalCFrame.writable,bumpOp] at ok ⊢
  have old : little ((window m ⟨a,8⟩).map LocalCFrame.value) = x :=
    (LocalCHash.wordLoad h).2.2.2
  let e := LocalCFrame.plan (bumpOp a post) (window m ⟨a,8⟩)
  have got : LocalCFrame.evaluate m (bumpOp a post) = some e := by
    simp [LocalCFrame.evaluate,LocalCFrame.legal,LocalCFrame.source,LocalCFrame.target,
      bumpOp, live, show (window m ⟨a,8⟩).all (LocalCFrame.writable
        (.update a 8 (fun xs => encode (little xs + 1)) post)) = true from writable,
      LocalCFrame.plan,e,LocalCHash.encodeSize]
  have writes : e.writes = (encode (x+1)).map Cell.byte := by
    simp [e,bumpOp,LocalCFrame.plan,old]
  refine ⟨_,_,LocalCHash.assigned (.update _ _) (LocalCHash.wordVisible h) small got writes,?_⟩
  cases post <;> simp [e,bumpOp,LocalCFrame.plan,old,number,LocalCHash.decoded small]

theorem bumped (p : Policy) (h : word v m a 8 = some x) (small : x+1 < 2^64) (post : Bool) :
    ∃ u, Updated v m u a (x+1) ∧ ∀ {k : Nat → Code} {t},
      (∀ y, Inserts v (k y) (k y)) → Run v p (k (if post then x else x+1)) u t →
      Run v p (bump v a post k) m t := by
  obtain ⟨u,e,step,val⟩ := increased h small post
  refine ⟨u,⟨step.written,step.same⟩,?_⟩
  intro k t add next
  obtain ⟨es,ran⟩ := next.exec
  rw [← val] at ran
  exact ⟨bumpInserts add, _, fun f => LocalCHash.storeEval step (ran f)⟩

run_cmd do
  checkNativeProofAxioms ``Run.thenDo
  checkNativeProofAxioms ``Run.skip
  checkNativeProofAxioms ``Run.read
  checkNativeProofAxioms ``Same.wordAt
  checkNativeProofAxioms ``Same.live
  checkNativeProofAxioms ``Same.trans
  checkNativeProofAxioms ``Mapped.trans
  checkNativeProofAxioms ``Mapped.onRange
  checkNativeProofAxioms ``Static.after
  checkNativeProofAxioms ``Static.pub
  checkNativeProofAxioms ``Static.space
  checkNativeProofAxioms ``Mapped.ofRange
  checkNativeProofAxioms ``Updated.map
  checkNativeProofAxioms ``Updated.keep
  checkNativeProofAxioms ``assignInserts
  checkNativeProofAxioms ``assigned
  checkNativeProofAxioms ``bumpInserts
  checkNativeProofAxioms ``increased
  checkNativeProofAxioms ``bumped

end NativeProof.LocalCPrepare
