import LocalCCommitFields

/-!
The owner update after the caller's miss and null output, with
error already known to be zero. Read the stored insert and growth
flags and the operands of both field assignments. Choose
the order incoming, c for entries, c for len, then the postfix update
and the aggregate store. The old length supplies the actual subscript.
-/
namespace NativeProof.LocalCCommit
open LocalCFrame (Visible Memory Byte inside)
open LocalCEvaluation (Policy Inserts)
open LocalCPrepare (Static Same Run Answer used count bump bumped bumpInserts)
open LocalCAppend (ident)
open LocalCEntry (Stamp Words Written placed chain)
open LocalCHash (load loadInserts bucket)
open LocalCInput (put putInserts)
open LocalCTest (word)
open LocalCLookupIO (seq)
open LocalCTableInit (Zero)

def write (v : Visible) (xs : List Byte) :=
  load v 48 8 fun c => load v 48 8 fun ptr =>
    bump v (ptr+8) true fun old => put v (c+24+old*16) xs

def append (v : Visible) := incoming v (write v)

def growth (v : Visible) :=
  load v 228 4 fun grows =>
    if grows = 0 then append v else seq (fields v) (append v)

def program (v : Visible) :=
  load v 216 8 fun insert => if insert = 0 then .done () else growth v

theorem writeInserts (v : Visible) (xs : List Byte) : Inserts v (write v xs) (write v xs) :=
  loadInserts fun _ => loadInserts fun _ => bumpInserts fun _ => putInserts ..

theorem appendInserts (v : Visible) : Inserts v (append v) (append v) :=
  incomingInserts (writeInserts v)

private theorem onGrowth (v : Visible) (x : Nat) :
    let q := if x = 0 then append v else seq (fields v) (append v)
    Inserts v q q := by
  dsimp only
  split
  · exact appendInserts v
  · exact LocalCHash.joinInserts (fieldsInserts v) (appendInserts v)

private theorem onInsert (v : Visible) (x : Nat) :
    let q := if x = 0 then .done () else growth v
    Inserts v q q := by
  dsimp only
  split
  · exact .done
  · exact loadInserts (onGrowth v)

theorem programInserts (v : Visible) : Inserts v (program v) (program v) :=
  loadInserts (onInsert v)

variable {v : Visible} {m u : Memory} {key val : List Byte} {a id : Nat}

theorem appended (p : Policy) (s : Static v m)
    (ptr : word v m 48 8 = some a) (lo : 256 ≤ a) (hi : a+40 ≤ 864)
    (left : word v m 6992 8 = some (ident 0 key))
    (right : word v m 7000 8 = some (ident (used 0 key) val))
    (stamp : Stamp v m u a id) :
    ∃ t, Run v p (append v) u t ∧ Written v m t a id (a+24) (ids key val) := by
  have keep {b : Nat} (far : b+8 ≤ a ∨ a+24 ≤ b) : Same m u b 8 :=
    fun _ _ => stamp.frame _ (by simp only [inside]; omega)
  have owner := (keep (b := 48) (by omega)).wordAt ptr
  obtain ⟨r,update,inc⟩ := bumped p stamp.words.length (by decide) true
  have final := s.after (stamp.map.trans update.map)
  obtain ⟨t,last,w⟩ := placed (bs := ids key val) p
    (final.pub (a := a+24) (by rw [width]; omega)) (final.space (by rw [width]; omega))
  have saved : Words v r a id 1 :=
    ⟨(update.keep (by omega)).wordAt stamp.words.head,update.got,
      (update.keep (by omega)).wordAt stamp.words.capacity⟩
  refine ⟨t,?_,saved.after (w.same (Or.inl (Nat.le_refl _))),w.image,
    stamp.map.trans (update.map.trans (LocalCPrepare.mapped w)),?_⟩
  · apply incomingRun (s.after stamp.map)
      ((keep (b := 6992) (by omega)).wordAt left) ((keep (b := 7000) (by omega)).wordAt right)
      (writeInserts v)
    unfold write
    apply Run.read owner (fun _ => loadInserts fun _ => bumpInserts fun _ => putInserts ..)
    apply Run.read owner (fun _ => bumpInserts fun _ => putInserts ..)
    exact inc (k := fun old => put v (a+24+old*16) (ids key val)) (fun _ => putInserts ..) last
  · intro j outside away
    have same := update.frame j (by simp only [inside] at outside ⊢; omega)
    exact (w.frame j away).trans (same.trans (stamp.frame j outside))

theorem committed (p : Policy) (s : Static v m) (answer : Answer v m key 0 1 1)
    (flag : word v m 216 8 = some 1) (id : word v m 7040 8 = some (count key val+1))
    (left : word v m 6992 8 = some (ident 0 key))
    (right : word v m 7000 8 = some (ident (used 0 key) val))
    (owners : Zero m 256 608) :
    ∃ t, Run v p (program v) m t ∧ Written v m t (chain (bucket key).val)
      (count key val+1) (chain (bucket key).val+24) (ids key val) := by
  have index := (bucket key).isLt
  let a := chain (bucket key).val
  have ptr : word v m 48 8 = some a := answer.chain
  have lo : 256 ≤ a := by unfold a chain; omega
  have hi : a+40 ≤ 864 := by unfold a chain; omega
  have small : count key val+1 < 2^64 := by unfold count used; split <;> split <;> decide
  obtain ⟨u,first,stamp⟩ := stamped p s ptr lo (by omega) id small answer.capacity owners
  obtain ⟨t,last,result⟩ := appended p s ptr lo hi left right stamp
  refine ⟨t,?_,result⟩
  apply Run.read flag (onInsert v)
  exact Run.read answer.growth (onGrowth v) (first.thenDo last)

run_cmd do
  checkNativeProofAxioms ``writeInserts
  checkNativeProofAxioms ``appendInserts
  checkNativeProofAxioms ``programInserts
  checkNativeProofAxioms ``appended
  checkNativeProofAxioms ``committed

end NativeProof.LocalCCommit
