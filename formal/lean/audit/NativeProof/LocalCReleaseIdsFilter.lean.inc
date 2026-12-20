import LocalCReleaseIdsScan

/-!
The three filters in record_snapshot all scan the same intact journal.
Even when during_call differs, binding d precedes the test. A rejected
entry carries first unchanged. An accepted one emits its stored ID and
clears first for the next iteration.
-/
namespace NativeProof.LocalCReleaseIds
open LocalCFrame (Memory Visible)
open LocalCEvaluation (Event Inserts)
open LocalCRecord (Code retainSeq discardInserts)
open LocalCRecordTail (pair)
open LocalCLookupIO (seq)
open LocalCSnapshotIO (char charInserts)
open LocalCHash (perform performInserts readEvent)

inductive Group where
  | inside | caller | retired

def Group.during : Group → Nat
  | .inside | .retired => 1
  | .caller => 0

def Group.payload : Group → Int
  | .inside | .caller => 1
  | .retired => 0

def choose (audit : Bool) (during : Nat) (payload : Int) (first : Bool)
    (k : Bool → Code) (d : Drop) : Code :=
  if d.during ≠ during then k first
  else if 0 ≤ payload ∧ (d.payload : Int) ≠ payload then k first
  else seq (LocalCRecord.print audit (pair first d.id)) (k false)

def select (v : Visible) (audit : Bool) (g : Group) : Body :=
  fun j first k => perform v (.load (slot j) 16) fun e =>
    choose audit g.during g.payload first k (decode e.reads)

def releaseIds (v : Visible) (audit : Bool) (g : Group) :=
  seq (char audit 91) (seq (scan v (select v audit g) 2 0 true) (char audit 93))

def firstAt (g : Group) (j : Nat) : Bool :=
  match g with
  | .inside => j == 0
  | .caller | .retired => true

def selected (m : Memory) (g : Group) (j : Nat) : List Event :=
  readEvent m (slot j) 16 :: match g with
  | .inside => [idEvent (j == 0) (j+1)]
  | .caller | .retired => []

def releases (m : Memory) (n : Nat) (g : Group) :=
  charEvent 91 :: (pass m (selected m g) 0 n ++ [charEvent 93])

variable {v : Visible} {m : Memory} {n : Nat}

theorem selectKept (v : Visible) (g : Group) :
    Kept v (select v false g) (select v true g) := by
  intro j first k l next
  unfold select
  apply performInserts
  intro e
  unfold choose
  split
  · exact next first
  split
  · exact next first
  · exact retainSeq (discardInserts ..) (next false)

theorem selectTrace (entries : Journal v m n) (g : Group) :
    Executes m (select v false g) (select v true g) n (firstAt g) (selected m g) := by
  intro j hj k l es next
  have current := entries.entries j hj
  have bound := entries.limit
  unfold select selected
  refine Trace.fetch
    (k := fun bs => choose false g.during g.payload (firstAt g j) k (decode bs))
    (l := fun bs => choose true g.during g.payload (firstAt g j) l (decode bs))
    current.pub current.live ?_
  simp only [current.fields]
  cases g with
  | inside =>
    rw [show firstAt .inside (j+1) = false by simp [firstAt]] at next
    exact (Trace.number (j == 0) (j+1) (by omega)).thenDo next
  | caller | retired => exact next

theorem releaseInserts (v : Visible) (g : Group) :
    Inserts v (releaseIds v false g) (releaseIds v true g) :=
  retainSeq (charInserts 91) (retainSeq
    (scanInserts (selectKept v g) 2 0 true) (charInserts 93))

theorem releaseTrace (entries : Journal v m n) (g : Group) :
    Trace m (releaseIds v false g) (releaseIds v true g) (releases m n g) := by
  have scanOK := scanTrace entries (selectTrace entries g) 2 0 n (Nat.zero_add n).symm entries.limit
  rw [show firstAt g 0 = true by cases g <;> rfl] at scanOK
  exact (Trace.putChar 91).thenDo (scanOK.thenDo (Trace.putChar 93))

run_cmd do
  checkNativeProofAxioms ``selectKept
  checkNativeProofAxioms ``selectTrace
  checkNativeProofAxioms ``releaseInserts
  checkNativeProofAxioms ``releaseTrace

end NativeProof.LocalCReleaseIds
