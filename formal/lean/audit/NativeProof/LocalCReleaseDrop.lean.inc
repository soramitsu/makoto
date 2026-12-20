import LocalCReleaseFind

/-!
The successful payload path short-circuits the modulus test. The drop
initializer reads the ID, inside flag and payload classification before
the postfix increment. The selected prefix of drops occupies 7048..7080.
-/
namespace NativeProof.LocalCCleanup
open LocalCFrame (Memory Visible Cell window inside)
open LocalCPrepare (Static Run Same bump bumpInserts bumped putRun mapped)
open LocalCEvaluation (Inserts Policy)
open LocalCInput (put putInserts)
open LocalCHash (load loadInserts encode octets joinInserts)
open LocalCTest (word)
open LocalCImages (Code)
open LocalCLookupIO (seq)

def dropBytes (id active n : Nat) :=
  encode id ++ octets 4 active ++ octets 4 (if n ≤ 8 then 1 else 0)

def dropStore (v : Visible) (id active n : Nat) :=
  bump v 6984 true fun j => put v (7048+16*j) (dropBytes id active n)

def dropSize (v : Visible) : Code :=
  load v 904 8 fun n =>
    if n ≤ 8 then .done () else requireWord v 904 (fun size => size % 48 == 0)

def dropFields (v : Visible) :=
  load v 912 8 fun id =>
    load v 880 4 fun active =>
      load v 904 8 fun n => dropStore v id active n

def dropLog (v : Visible) :=
  seq (requireWord v 6984 (fun j => decide (j < 80)))
    (seq (dropSize v) (dropFields v))

structure Dropped (v : Visible) (m u : Memory) (i n : Nat) : Prop where
  s : Static v u
  drops : word v u 6984 8 = some (i+1)
  drop : window u ⟨7048+16*i,16⟩ = (dropBytes (i+1) 1 n).map Cell.byte
  frame : ∀ j, (j < 6984 ∨ 6992 ≤ j) → (j < 7048+16*i ∨ 7048+16*i+16 ≤ j) → u j = m j

variable {v : Visible} {m u : Memory} {i n : Nat}

theorem dropBytesWidth (id active size : Nat) :
    (dropBytes id active size).length = 16 := by
  simp [dropBytes,LocalCHash.encodeSize,LocalCHash.octetSize]

theorem dropStoreInserts (v : Visible) (id active n : Nat) :
    Inserts v (dropStore v id active n) (dropStore v id active n) :=
  bumpInserts fun _ => putInserts ..

theorem dropSizeInserts (v : Visible) : Inserts v (dropSize v) (dropSize v) := by
  unfold dropSize
  apply loadInserts
  intro n
  split
  · exact .done
  · exact requireInserts

theorem dropLogInserts (v : Visible) : Inserts v (dropLog v) (dropLog v) :=
  joinInserts requireInserts (joinInserts (dropSizeInserts v)
    (loadInserts fun _ => loadInserts fun _ => loadInserts fun _ => dropStoreInserts ..))

theorem storeDrop (p : Policy) (s : Static v m)
    (drops : word v m 6984 8 = some i) (idx : i < 2) (n : Nat) :
    ∃ u, Run v p (dropStore v (i+1) 1 n) m u ∧ Dropped v m u i n := by
  obtain ⟨t,incr,step⟩ := bumped p drops (by omega) true
  obtain ⟨u,save,w⟩ := putRun p (s.after incr.map) (7048+16*i) (dropBytes (i+1) 1 n)
    (by rw [dropBytesWidth]; omega)
  have kept : Same t u 6984 8 := w.same (by omega)
  refine ⟨u,step (fun _ => putInserts ..) save,(s.after incr.map).after (mapped w),
    kept.wordAt incr.got,?_,?_⟩
  · have bytes := w.image
    rw [dropBytesWidth] at bytes
    exact bytes
  · intro j counter away
    rw [w.frame _ (by simp only [inside,dropBytesWidth]; omega)]
    exact incr.frame j (by simp only [inside]; omega)

theorem dropped (p : Policy) (s : Static v m)
    (size : word v m 904 8 = some n) (identity : word v m 912 8 = some (i+1))
    (active : word v m 880 4 = some 1) (drops : word v m 6984 8 = some i)
    (idx : i < 2) (len : n ≤ 8) :
    ∃ u, Run v p (dropLog v) m u ∧ Dropped v m u i n := by
  have ok := required (test := fun j => decide (j < 80)) p drops
    (decide_eq_true (by omega))
  have checked : Run v p (dropSize v) m m := by
    unfold dropSize
    apply Run.read size
    · intro n
      split
      · exact .done
      · exact requireInserts
    rw [if_pos len]
    exact Run.skip
  obtain ⟨u,run,result⟩ := storeDrop p s drops idx n
  refine ⟨u,ok.thenDo (checked.thenDo ?_),result⟩
  unfold dropFields
  apply Run.read identity (fun _ => loadInserts fun _ =>
    loadInserts fun _ => dropStoreInserts ..)
  apply Run.read active (fun _ => loadInserts fun _ => dropStoreInserts ..)
  exact Run.read size (fun _ => dropStoreInserts ..) run

run_cmd do
  checkNativeProofAxioms ``dropBytesWidth
  checkNativeProofAxioms ``dropStoreInserts
  checkNativeProofAxioms ``dropSizeInserts
  checkNativeProofAxioms ``dropLogInserts
  checkNativeProofAxioms ``storeDrop
  checkNativeProofAxioms ``dropped

end NativeProof.LocalCCleanup
