import LocalCDirectSecond
import LocalCSecondInventory

/-!
Any evaluation of either program in the checked pair has the same
current allocation and release records. Counts and IDs are fixed by
the inputs even when the allocator returns retired addresses.
-/
namespace NativeProof.LocalCSecond
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Files Eval)
open LocalCEnter (Order)
open LocalCPrepare (Command count)
open LocalCReuse (plain observed)
open LocalCGuardLog (Difference)
open LocalCAppend (setup)
open LocalCLookupIO (seq)
open LocalCRecord (Code)

def Accounted (v : Visible) (p : Policy) (m : Memory) (f : Files) (program : Code)
    (base : Nat) (c : Command) :=
  ∀ z h es, Eval p program m f () z h es →
    Inventory v z base (grants c) (releases c) c.insert

variable {v : Visible} {p : Policy} {m : Memory} {f g : Files} {order : List (Fin 4)}
  {k l : List Byte} {c : Command} {a b : Nat} {delta : Difference} {o next : Order}
  {rev test arg report : Bool}

theorem every (done : Established v p m f g order o next rev test arg report k l c a b delta)
    (flag : c.insert ≤ 1) :
    let left := seq (seq (plain v order o next rev test k l c a b) (setup v))
      (branch v arg report false a b c)
    let right := seq (seq (observed v order o next rev test k l c a b delta) (setup v))
      (branch v arg report true a b c)
    Accounted v p m f left (count k l) c ∧ Accounted v p m g right (count k l) c := by
  obtain ⟨_,_,_,_,checked,_⟩ := done
  obtain ⟨_,_,_,_,⟨_,_,_,_,_,post,_⟩,_,raw,ran⟩ := checked.complete
  have records := inventory post flag
  constructor
  · intro z h es exec
    rw [← (LocalCLookup.unique raw exec).2.1]
    exact records
  · intro z h es exec
    rw [← (LocalCLookup.unique ran exec).2.1]
    exact records

run_cmd do
  checkNativeProofAxioms ``every

end NativeProof.LocalCSecond
