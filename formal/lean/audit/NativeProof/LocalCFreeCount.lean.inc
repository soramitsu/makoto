import LocalCPrepareWrite

/-!
The index in blocks[--live] is the new value from a single eight-byte
update. Its arithmetic is unsigned. The live-count hypothesis rules
out wraparound before the address calculation.
-/
namespace NativeProof.LocalCCleanup
open LocalCFrame (Memory Visible Action Cell window initialized writable plan evaluate)
open LocalCEvaluation (Policy Inserts)
open LocalCImages (Code)
open LocalCPrepare (Run Updated number)
open LocalCHash (perform performInserts Stored encode wordLoad)
open LocalCTest (little word)

def previous : Nat → Nat
  | 0 => 2^64 - 1
  | x+1 => x

def decrement : Action :=
  .update 864 8 (fun xs => encode (previous (little xs))) false

def pop (v : Visible) (next : Nat → Code) :=
  perform v decrement fun e => next (number e)

variable {m : Memory} {v : Visible} {k : Nat} {next : Nat → Code}

theorem popInserts (cont : ∀ j, Inserts v (next j) (next j)) :
    Inserts v (pop v next) (pop v next) :=
  performInserts fun _ => cont _

theorem decreased (live : word v m 864 8 = some (k+1)) (small : k ≤ 1) :
    ∃ u e, Stored v m 864 k decrement u e ∧ number e = k := by
  have bytes : (window m ⟨864,8⟩).all initialized = true := by
    unfold word LocalCTest.bytes at live
    split at live
    · exact (Bool.and_eq_true_iff.mp (by assumption)).2
    · cases live
  have space : (window m ⟨864,8⟩).all (writable decrement) = true := by
    apply List.all_eq_true.mpr
    intro c hc
    have h := List.all_eq_true.mp bytes c hc
    cases c <;> simp [initialized,writable,decrement] at h ⊢
  have old : little ((window m ⟨864,8⟩).map LocalCFrame.value) = k+1 :=
    (wordLoad live).2.2.2
  let e := plan decrement (window m ⟨864,8⟩)
  have step : evaluate m decrement = some e := by
    simp [evaluate,LocalCFrame.legal,LocalCFrame.source,LocalCFrame.target,
      decrement,bytes,show (window m ⟨864,8⟩).all (writable
        (.update 864 8 (fun xs => encode (previous (little xs))) false)) = true from space,
      plan,e,LocalCHash.encodeSize]
  have written : e.writes = (encode k).map Cell.byte := by simp [e,decrement,plan,old,previous]
  have bound : k < 2^64 := by omega
  refine ⟨_,_,LocalCHash.assigned (.update _ _) (LocalCHash.wordVisible live) bound step written,?_⟩
  simp [e,decrement,plan,number,old,previous,LocalCHash.decoded bound]

theorem popped (p : Policy) (live : word v m 864 8 = some (k+1)) (small : k ≤ 1) :
    ∃ u, Updated v m u 864 k ∧ ∀ {next : Nat → Code} {t},
      (∀ j, Inserts v (next j) (next j)) → Run v p (next k) u t → Run v p (pop v next) m t := by
  obtain ⟨u,e,step,val⟩ := decreased live small
  refine ⟨u,⟨step.written,step.same⟩,?_⟩
  intro next t add rest
  obtain ⟨es,ran⟩ := rest.exec
  rw [← val] at ran
  exact ⟨popInserts add,_,fun f => LocalCHash.storeEval step (ran f)⟩

run_cmd do
  checkNativeProofAxioms ``popInserts
  checkNativeProofAxioms ``decreased
  checkNativeProofAxioms ``popped

end NativeProof.LocalCCleanup
