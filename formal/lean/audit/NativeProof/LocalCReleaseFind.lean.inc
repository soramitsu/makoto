import LocalCPrepareCapture

/-!
For the first-row input drops the requested pointer is always in the
first live slot. A mismatch exits this fragment. A successful find reads
the live count on the guard and again on CHECK. checked_release and
release execute two distinct searches, with separate extent and alignment
loads between them.
-/
namespace NativeProof.LocalCCleanup
open LocalCFrame (Memory Visible)
open LocalCPrepare (Run)
open LocalCEvaluation (Inserts Policy)
open LocalCHash (load loadInserts joinInserts)
open LocalCTest (word)
open LocalCImages (Code)
open LocalCLookupIO (seq)

def requireWord (v : Visible) (addr : Nat) (test : Nat → Bool) : Code :=
  load v addr 8 fun n => if test n then .done () else .stop

def liveCheck (v : Visible) := requireWord v 864 (fun n => decide (0 < n))

def firstSlot (v : Visible) (ptr : Nat) :=
  seq (liveCheck v) (seq (requireWord v 896 (fun p => p == ptr)) (liveCheck v))

def releaseCheck (v : Visible) (extent alignment : Nat) :=
  seq (requireWord v 904 (fun size => extent == size))
    (requireWord v 904 (fun size => alignment == if size ≤ 8 then 1 else 8))

def findTwice (v : Visible) (ptr n : Nat) :=
  seq (firstSlot v ptr) (seq (releaseCheck v n 1) (firstSlot v ptr))

variable {v : Visible} {m : Memory} {a n k : Nat} {test : Nat → Bool}

theorem requireInserts : Inserts v (requireWord v a test) (requireWord v a test) := by
  unfold requireWord
  apply loadInserts
  intro x
  split
  · exact .done
  · exact .stop

theorem required (p : Policy) (got : word v m a 8 = some n) (ok : test n = true) :
    Run v p (requireWord v a test) m m := by
  unfold requireWord
  apply Run.read got
  · intro x
    split
    · exact .done
    · exact .stop
  rw [if_pos ok]
  exact Run.skip

theorem firstSlotInserts (v : Visible) (ptr : Nat) :
    Inserts v (firstSlot v ptr) (firstSlot v ptr) :=
  joinInserts requireInserts (joinInserts requireInserts requireInserts)

theorem findTwiceInserts (v : Visible) (ptr n : Nat) :
    Inserts v (findTwice v ptr n) (findTwice v ptr n) :=
  joinInserts (firstSlotInserts ..)
    (joinInserts (joinInserts requireInserts requireInserts) (firstSlotInserts ..))

theorem foundTwice (p : Policy) (live : word v m 864 8 = some (k+1))
    (ptr : word v m 896 8 = some a) (size : word v m 904 8 = some n) (len : n ≤ 8) :
    Run v p (findTwice v a n) m m := by
  have check : Run v p (liveCheck v) m m :=
    required (test := fun x => decide (0 < x)) p live (by simp)
  have found : Run v p (firstSlot v a) m m :=
    check.thenDo ((required (test := fun x => x == a) p ptr (by simp)).thenDo check)
  have valid : Run v p (releaseCheck v n 1) m m :=
    (required (test := fun x => n == x) p size (by simp)).thenDo
      (required (test := fun x => 1 == if x ≤ 8 then 1 else 8) p size (by simp [len]))
  exact found.thenDo (valid.thenDo found)

run_cmd do
  checkNativeProofAxioms ``requireInserts
  checkNativeProofAxioms ``required
  checkNativeProofAxioms ``firstSlotInserts
  checkNativeProofAxioms ``findTwiceInserts
  checkNativeProofAxioms ``foundTwice

end NativeProof.LocalCCleanup
