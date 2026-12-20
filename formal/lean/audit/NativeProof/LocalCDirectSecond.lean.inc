import LocalCDirectSecondEntry
import LocalCSecondChoice

/-!
The second command is fixed by the input. A successful insertion reaches
owner commit. The two paths with an empty table also run the snapshot.
The reported request and serial, and all preconditions on the second
call, are derived from the prefix starting at construction.
-/
namespace NativeProof.LocalCSecond
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Files matchesFiles)
open LocalCEnter (Order)
open LocalCPrepare (Command Valid Initial count)
open LocalCAppend (Spare)
open LocalCTableInit (Zero)
open LocalCReuse (Plan)
open LocalCGuardLog (Difference)

def Established (v : Visible) (p : Policy) (m : Memory) (f g : Files)
    (order : List (Fin 4)) (o next : Order) (rev test arg report : Bool)
    (k l : List Byte) (c : Command) (a b : Nat) (delta : Difference) :=
  Through v p m f g order o next rev test k l c a b delta
    (branch v arg report false a b c) (branch v arg report true a b c)
    (result v (count k l) a b c) (line c) (status (count k l) c)

variable {v : Visible} {m : Memory} {f g : Files} {order : List (Fin 4)}
  {k l : List Byte} {c : Command} {a b : Nat} {delta : Difference}

theorem secondCall (p : Policy) (o next : Order) (rev test arg report : Bool) (io : matchesFiles f g)
    (fresh : g 5 = LocalStdioEffects.initial 5) (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (init : Initial v m) (zero : Zero m 4384 16) (grant : Spare v m)
    (perm : order.Perm [0,1,2,3]) (first : Valid ⟨c.rows,1,1,k,l⟩) (more : 2 ≤ c.rows)
    (good : Valid c) (plan : Plan a b c.key c.val) :
    Established v p m f g order o next rev test arg report k l c a b delta :=
  joined p plan (LocalCReuse.secondRow p o next rev test io fresh different init zero grant
    perm first more good plan) (fun same call => execute p arg report same call (limit k l) good plan)

run_cmd do
  checkNativeProofAxioms ``secondCall

end NativeProof.LocalCSecond
