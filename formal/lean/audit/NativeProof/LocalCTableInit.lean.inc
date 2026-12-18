import LocalCTableInitArray

/-!
mk_fn21 in the original and instrumented process, followed by the
declaration that receives its result. Both functions contain the six
(void)&v expressions. Each operand denotes a declared fixed-size local.
Forming and discarding its address performs no lvalue conversion.

Use one representative placement with the caller's table at 64,
v0 through v3 at 4096 + 24*i, v4 at 4192 and v5 at 4288. The result
is stored at 64 only after the aggregate read of v5. The scratch frame
is still in the byte map here. Ending the storage duration is separate.
-/
namespace NativeProof.LocalCTableInit
open LocalCFrame (Visible Memory)
open LocalCMove (Public Writable)
open LocalCEvaluation (Policy Files Eval Inserts)
open LocalCLookupIO (seq appendEval)

def vectors :=
  seq (seq (seq (clear 4096 24) (clear 4120 24)) (clear 4144 24)) (clear 4168 24)

def build (order : List (Fin 4)) :=
  seq (seq vectors (array order)) (copy 4192 4288 96)

def program (order : List (Fin 4)) := seq (build order) (copy 4288 64 96)

variable {v : Visible} {m : Memory} {order : List (Fin 4)}

theorem insertion (pub : Public v 64 96) (scratch : Public v 4096 288) :
    Inserts v (program order) (program order) := by
  have part (a n : Nat) (lo : 4096 ≤ a) (hi : a+n ≤ 4384) := portion scratch lo hi
  have seed (a : Nat) (lo : 4096 ≤ a) (hi : a+24 ≤ 4384) :
      Inserts v (clear a 24) (clear a 24) := putInserts (part _ _ lo hi) _
  have init : Inserts v vectors vectors :=
    seqInserts (seqInserts (seqInserts (seed 4096 (by decide) (by decide))
      (seed 4120 (by decide) (by decide))) (seed 4144 (by decide) (by decide)))
      (seed 4168 (by decide) (by decide))
  have a := part 4096 96 (by decide) (by decide)
  have b := part 4192 96 (by decide) (by decide)
  have c := part 4288 96 (by decide) (by decide)
  exact seqInserts (seqInserts (seqInserts init (arrayInserts a b)) (copyInserts b c))
    (copyInserts c pub)

theorem seeded (p : Policy) (free : Writable m 4096 288) :
    Produced p m vectors 4096 96 4 := by
  have first := cleared p (space (b := 4096) (k := 24) free (by decide) (by decide))
  have second := first.extend (s := clear 4120 24) (k := 24) (h := 1) fun _ _ same =>
    cleared p (same.later (space free (by decide) (by decide)))
  have third := second.extend (s := clear 4144 24) (k := 24) (h := 1) fun _ _ same =>
    cleared p (same.later (space free (by decide) (by decide)))
  exact third.extend (s := clear 4168 24) (k := 24) (h := 1) fun _ _ same =>
    cleared p (same.later (space free (by decide) (by decide)))

theorem prepared (p : Policy) (perm : order.Perm [0,1,2,3]) (free : Writable m 4096 288) :
    Produced p m (build order) 4096 288 11 := by
  have arrayReady := (seeded p free).extend (s := array order) (k := 96) (h := 5)
    fun _ zero same => aggregate p perm zero (same.later (space free (by decide) (by decide)))
  apply arrayReady.extend (s := copy 4192 4288 96) (k := 96) (h := 2)
  intro t zero same
  have v4 : Zero t 4192 96 := by
    intro j hj
    change t (4096+96+j) = _
    rw [Nat.add_assoc]
    exact zero _ (by omega)
  exact copied p v4 (same.later (space free (by decide) (by decide)))

theorem checked (p : Policy) (perm : order.Perm [0,1,2,3])
    (pub : Public v 64 96) (space : Writable m 64 96)
    (scratch : Public v 4096 288) (free : Writable m 4096 288) :
    Inserts v (program order) (program order) ∧
    ∃ u es, (∀ f, Eval p (program order) m f () u f es) ∧
      (∀ j, j < 96 → u (64+j) = .byte 0) ∧
      (∀ j, (j < 64 ∨ 160 ≤ j) → (j < 4096 ∨ 4384 ≤ j) → u j = m j) ∧
      Writable u 4096 288 ∧ es.length = 13 := by
  obtain ⟨t,es,first,zero,before,ny⟩ := prepared p perm free
  have v5 : Zero t 4288 96 := by
    intro j hj
    change t (4096+192+j) = _
    rw [Nat.add_assoc]
    exact zero _ (by omega)
  have dst : Writable t 64 96 := by
    intro j hj
    rw [before _ (Or.inl (by omega))]
    exact space _ hj
  obtain ⟨out,ns,last,done,after,nz⟩ := copied p v5 dst
  refine ⟨insertion pub scratch,out,es ++ ns,
    fun f => appendEval (k := fun _ => copy 4288 64 96) (first f) (last f),done,
    fun j a b => (after j a).trans (before j b),?_,by rw [List.length_append,ny,nz]⟩
  intro j hj
  rw [after _ (Or.inr (by omega))]
  exact zeroWritable zero _ hj

theorem orderControls :
    ([2,0,3,1] : List (Fin 4)).Perm [0,1,2,3] ∧
    ¬ ([0,0,2,3] : List (Fin 4)).Perm [0,1,2,3] ∧
    ¬ ([0,1,2] : List (Fin 4)).Perm [0,1,2,3] := by decide

run_cmd do
  checkNativeProofAxioms ``insertion
  checkNativeProofAxioms ``seeded
  checkNativeProofAxioms ``prepared
  checkNativeProofAxioms ``checked
  checkNativeProofAxioms ``orderControls

end NativeProof.LocalCTableInit
