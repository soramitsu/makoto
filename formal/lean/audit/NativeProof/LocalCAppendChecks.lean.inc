import LocalCAppendCall

/-!
The scalar tags in mk_fn28, mk_fn29 and mk_fn22 are projected to
values. On success the old value has tag zero. Clear inside, then
evaluate all three consistency checks in the caller. The second
check reads grows again before it reads the refusal index.
-/
namespace NativeProof.LocalCAppend
open LocalCFrame (Visible Memory Byte inside)
open LocalCPrepare (Run Static Mapped Same Answer putRun mapped)
open LocalCImages (Code)
open LocalCTest (word)
open LocalCHash (load loadInserts)
open LocalCEvaluation (Policy Inserts)
open LocalCInput (put)
open LocalCLookupIO (seq)

def tags (ok : Bool) : Nat × Nat :=
  let tag28 : Nat := if ok then 0 else 1
  let value29 : Nat := if tag28 = 1 then 0 else 1
  if value29 = 0 then (1,0) else (0,0)

def extent (v : Visible) : Code :=
  load v 7032 8 fun size =>
  load v 228 4 fun grow =>
    if grow = 0 then .stop else
    load v 232 8 fun next => if size = next * 48 % 2^64 then .done () else .stop

def refusedAt (v : Visible) (error : Nat) : Code :=
  load v 228 4 fun grow =>
    if grow = 0 then .stop else
    load v 6976 8 fun refuse =>
      if error = (if refuse = 1 then 1 else 0) then .done () else .stop

def oldTag (v : Visible) (tag : Nat) : Code :=
  load v 224 4 fun hit => if tag = hit then .done () else .stop

def checks (v : Visible) :=
  seq (extent v) (seq (refusedAt v (tags true).1) (oldTag v (tags true).2))

def finish (v : Visible) := seq (put v 880 [0,0,0,0]) (checks v)

variable {v : Visible} {m u : Memory} {r : Nat} {key : List Byte}

theorem charges (p : Policy) (lookup : Answer v m key 0 1 1)
    (request : word v m 7032 8 = some 48) : Run v p (extent v) m m := by
  apply Run.read request
  · intro size
    apply loadInserts
    intro grow
    split
    · exact .stop
    apply loadInserts
    intro next
    split
    · exact .done
    · exact .stop
  apply Run.read lookup.growth
  · intro grow
    split
    · exact .stop
    apply loadInserts
    intro next
    split
    · exact .done
    · exact .stop
  rw [if_neg (by decide : ¬ 1 = 0)]
  apply Run.read lookup.capacity
  · intro next
    split
    · exact .done
    · exact .stop
  exact Run.skip

theorem status (p : Policy) (lookup : Answer v m key 0 1 1)
    (attempt : word v m 6976 8 = some r) (ok : r ≠ 1) :
    Run v p (refusedAt v (tags true).1) m m := by
  have test (n : Nat) :
      let q : Code := if (tags true).1 = (if n = 1 then 1 else 0) then .done () else .stop
      Inserts v q q := by
    dsimp only
    by_cases pos : n = 1
    · rw [if_pos pos]
      exact .stop
    rw [if_neg pos]
    exact .done
  apply Run.read lookup.growth
  · intro grow
    split
    · exact .stop
    exact loadInserts test
  rw [if_neg (by decide : ¬ 1 = 0)]
  apply Run.read attempt test
  rw [if_neg ok]
  exact Run.skip

theorem verified (p : Policy) (lookup : Answer v m key 0 1 1)
    (request : word v m 7032 8 = some 48)
    (attempt : word v m 6976 8 = some r) (ok : r ≠ 1) : Run v p (checks v) m m := by
  have tag : Run v p (oldTag v (tags true).2) m m := by
    apply Run.read lookup.found
    · intro hit
      split
      · exact .done
      · exact .stop
    exact Run.skip
  exact (charges p lookup request).thenDo ((status p lookup attempt ok).thenDo tag)

structure Returned (v : Visible) (m u : Memory) : Prop where
  mapped : Mapped m u
  outside : word v u 880 4 = some 0
  same : ∀ j, j < 880 ∨ 884 ≤ j → u j = m j

theorem completed (p : Policy) (s : Static v m) (lookup : Answer v m key 0 1 1)
    (request : word v m 7032 8 = some 48)
    (attempt : word v m 6976 8 = some r) (ok : r ≠ 1) :
    ∃ u, Run v p (put v 880 [0,0,0,0]) m u ∧ Run v p (checks v) u u ∧ Returned v m u := by
  obtain ⟨u,clear,w⟩ := putRun p s 880 [0,0,0,0] (by decide)
  have live : LocalCMove.Readable u 880 4 := w.live
  have got : word v u 880 4 = some 0 := by
    rw [LocalCAggregate.publicWord (s.pub (by decide)) live]
    unfold LocalCImages.scalar
    have eq := w.bytes
    change (LocalCFrame.window u ⟨880,4⟩).map LocalCFrame.value = [0,0,0,0] at eq
    rw [eq]
    rfl
  have stay {a n : Nat} (h : a+n ≤ 880 ∨ 884 ≤ a) : Same m u a n := w.same h
  have run := verified p (sameAnswer lookup (stay (by decide)))
    ((stay (by decide)).wordAt request) ((stay (by decide)).wordAt attempt) ok
  refine ⟨u,clear,run,mapped w,got,?_⟩
  intro j hj
  exact w.frame j (by change ¬ (880 ≤ j ∧ j < 884);omega)

run_cmd do
  checkNativeProofAxioms ``charges
  checkNativeProofAxioms ``status
  checkNativeProofAxioms ``verified
  checkNativeProofAxioms ``completed

end NativeProof.LocalCAppend
