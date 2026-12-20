import LocalCReuseObject
import LocalCDispatch

/-!
mk_fn24 borrows the query. The length in mk_fn38 and both descriptor
reads on every taken mk_fn33 branch therefore access the caller's
actual key. The generated loop never reaches the fallback subscript.
On the missed path mk_fn27 reads the selected length and returns None.
-/
namespace NativeProof.LocalCSecond.Remove
open LocalCFrame (Memory Visible Byte window value)
open LocalCPrepare (Run Static zeroWord)
open LocalCDispatch (narrow noWrap step reduced Bytes)
open LocalCEvaluation (Policy Inserts)
open LocalCImages (Code)
open LocalCTest (word)
open LocalCEntry (cell zeroPart)
open LocalCTableInit (Zero)
open LocalCHash (load loadInserts key bucket)
open LocalCReuse (Object)

def scan (v : Visible) (slot : Nat) : Code :=
  load v (cell (slot % 4) + 8) 8 fun n =>
    if 0 < n then .stop else .done ()

def loop (v : Visible) (n : Nat) : Nat → Nat → Nat → Code
  | 0, i, h => if i < n then .stop else scan v h
  | fuel+1, i, h =>
    if i < n then
      load v 32 8 fun len => if i < len then
        load v 24 8 fun a =>
        load v (a+i) 1 fun b => loop v n fuel (narrow (i+1)) (step h b)
      else .stop
    else scan v h

def generated (v : Visible) := load v 32 8 fun len => loop v len 8 0 0

variable {v : Visible} {m : Memory} {p : Policy} {a base n fuel i h : Nat} {xs : List Byte}

theorem scanInserts (v : Visible) (h : Nat) : Inserts v (scan v h) (scan v h) := by
  unfold scan
  apply loadInserts
  intro len
  split
  · exact .stop
  · exact .done

theorem loopInserts (v : Visible) (n fuel i h : Nat) :
    Inserts v (loop v n fuel i h) (loop v n fuel i h) := by
  induction fuel generalizing i h with
  | zero =>
    rw [loop]
    split
    · exact .stop
    · exact scanInserts ..
  | succ fuel ih =>
    rw [loop]
    split
    · apply loadInserts
      intro len
      split
      · exact loadInserts fun _ => loadInserts fun _ => ih _ _
      · exact .stop
    · exact scanInserts ..

theorem progressed (small : h < 4) (size : n = i + xs.length) (limit : n ≤ 8)
    (room : xs.length ≤ fuel) (ptr : word v m 24 8 = some a) (len : word v m 32 8 = some n)
    (read : Bytes v m a i xs) (s : Static v m) (table : Zero m 64 96) :
    Run v p (loop v n fuel i h) m m := by
  induction xs generalizing h i fuel with
  | nil =>
    have stop : ¬ i < n := by simp [size]
    have zero : word v m (cell (h % 4) + 8) 8 = some 0 :=
      zeroWord (s.pub (by unfold cell;omega))
        (zeroPart table (by unfold cell;omega) (by unfold cell;omega))
    have empty : Run v p (scan v h) m m := by
      unfold scan
      apply Run.read zero
      · intro x
        split
        · exact .stop
        · exact .done
      exact Run.skip
    cases fuel <;> rw [loop,if_neg stop] <;> exact empty
  | cons b xs ih =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      have take : i < n := by simp [size]
      have head : word v m (a+i) 1 = some b.val := read 0 (by simp)
      rw [loop,if_pos take]
      apply Run.read len
      · intro x
        split
        · exact loadInserts fun _ => loadInserts fun _ => loopInserts ..
        · exact .stop
      rw [if_pos take]
      apply Run.read ptr (fun _ => loadInserts fun _ => loopInserts ..)
      apply Run.read head (fun _ => loopInserts ..)
      rw [noWrap (n := i+1) (by omega),reduced b small]
      exact ih (Nat.mod_lt _ (by decide)) (by simp only [size,List.length_cons];omega)
        (by simpa using room) read.tail

theorem borrowed (p : Policy) (s : Static v m) (obj : Object v m 0 base a 6992 24 xs)
    (table : Zero m 64 96) : Run v p (generated v) m m := by
  have ptr : word v m 24 8 = some a := by
    rw [LocalCAggregate.publicWord (s.pub (by decide))
      (LocalCAggregate.sliceLive (off := 0) obj.header (by decide))]
    exact congrArg (fun x => some x.ptr) obj.fields
  have len : word v m 32 8 = some xs.length := by
    rw [LocalCAggregate.publicWord (s.pub (by decide))
      (LocalCAggregate.sliceLive (off := 8) obj.header (by decide))]
    exact congrArg (fun x => some x.len) obj.fields
  have payload : Bytes v m a 0 xs := by
    intro j hj
    rw [Nat.zero_add]
    have hi := (obj.place.range (by intro e;simp [e] at hj)).2
    have live : LocalCMove.Readable m (a+j) 1 := by
      intro i hi
      rw [Nat.add_assoc]
      exact obj.bytes _ (by omega)
    rw [LocalCAggregate.publicWord (s.pub (by omega)) live]
    have same := obj.value
    rw [LocalCDecision.data,obj.fields] at same
    have item := congrArg (fun ys : List Byte => ys[j]?) same
    simp [window,hj] at item
    change some ((value (m (a+j))).val + 256*0) = _
    rw [item,Nat.mul_zero,Nat.add_zero]
  apply Run.read len (fun _ => loopInserts ..)
  exact progressed (by decide) (by simp) obj.limit obj.limit ptr len payload s table

run_cmd do
  checkNativeProofAxioms ``scanInserts
  checkNativeProofAxioms ``loopInserts
  checkNativeProofAxioms ``progressed
  checkNativeProofAxioms ``borrowed

end NativeProof.LocalCSecond.Remove
