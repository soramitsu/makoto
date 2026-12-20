import LocalCDirectSecond
import LocalCDirectReuseIff

/-!
When the allocator choices for individual inputs are valid, either
execution reaches the specified second result exactly when the input
ranges are disjoint. There is no disjointness requirement with an
allocation released on the previous row.
-/
namespace NativeProof.LocalCSecond
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Files matchesFiles)
open LocalCEnter (Order)
open LocalCPrepare (Command Valid Initial)
open LocalCAppend (Spare setup)
open LocalCTableInit (Zero)
open LocalCGuardLog (Difference)
open LocalCLookupIO (seq)
open LocalCReuse (Plan Place plain observed Finishes firstPart)
open LocalCRecord (Code)

variable {v : Visible} {m : Memory} {f g : Files} {order : List (Fin 4)}
  {k l : List Byte} {c : Command} {a b : Nat} {delta : Difference}

theorem earlierRun {p : Policy} {q r tail : Code} (exec : Finishes p m f (seq (seq q r) tail)) :
    Finishes p m f q := by
  obtain ⟨_,_,_,run⟩ := exec
  obtain ⟨_,_,_,init⟩ := firstPart run
  exact firstPart init

theorem finishesIff (p : Policy) (o next : Order) (rev test arg report : Bool)
    (io : matchesFiles f g) (fresh : g 5 = LocalStdioEffects.initial 5)
    (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (init : Initial v m) (zero : Zero m 4384 16) (grant : Spare v m)
    (perm : order.Perm [0,1,2,3]) (first : Valid ⟨c.rows,1,1,k,l⟩) (more : 2 ≤ c.rows)
    (good : Valid c) (ka : Place a c.key) (vb : Place b c.val) :
    let apart := a+c.key.length ≤ b ∨ b+c.val.length ≤ a
    let left := seq (seq (plain v order o next rev test k l c a b) (setup v))
      (branch v arg report false a b c)
    let right := seq (seq (observed v order o next rev test k l c a b delta) (setup v))
      (branch v arg report true a b c)
    (Finishes p m f left ↔ apart) ∧ (Finishes p m g right ↔ apart) := by
  intro apart left right
  have earlier := LocalCReuse.finishesIff p o next rev test io fresh different init zero grant
    perm first more good ka vb
  have both (h : apart) : Finishes p m f left ∧ Finishes p m g right := by
    obtain ⟨_,_,_,_,checked,_⟩ :=
      secondCall p o next rev test arg report io fresh different init zero grant
        perm first more good (a := a) (b := b) ⟨ka,vb,h⟩
    obtain ⟨_,_,_,_,_,_,raw,ran⟩ := checked.complete
    exact ⟨⟨_,_,_,raw⟩,⟨_,_,_,ran⟩⟩
  exact ⟨⟨fun done => earlier.1.mp (earlierRun done),fun h => (both h).1⟩,
    ⟨fun done => earlier.2.mp (earlierRun done),fun h => (both h).2⟩⟩

run_cmd do
  checkNativeProofAxioms ``earlierRun
  checkNativeProofAxioms ``finishesIff

end NativeProof.LocalCSecond
