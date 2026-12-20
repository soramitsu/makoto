import LocalCDirectCleanupText
import LocalCReady
import LocalCCleanupFinish

/-!
End-to-end first System refusal. Retain the link between the state at
the drop boundary and the state before snapshot. The old allocation
events remain in their original slots, followed by the release records.
Both evaluations are constructed from the caller's initial conditions.
-/
namespace NativeProof.LocalCCleanup
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Files Eval matchesFiles necessary)
open LocalCEnter (Order Checked plain observed)
open LocalCPrepare (Initial Command Valid count event Same Static clock)
open LocalCAppend (Spare setup generated watchedBody Denied)
open LocalCGuardLog (Difference)
open LocalCLookupIO (seq)
open LocalCHash (joinInserts joinEval)

def prefixCode (v : Visible) (order : List (Fin 4)) (o : Order) (rev : Bool) (c : Command) :=
  seq (plain v (LocalCPrepare.start v order c) o) (seq (setup v) (generated v rev))

def original (v : Visible) (order : List (Fin 4)) (o : Order) (rev : Bool) (c : Command) :=
  seq (prefixCode v order o rev c) (cleanup v c.key c.val false)

def measured (v : Visible) (order : List (Fin 4)) (o : Order) (rev : Bool)
    (c : Command) (delta : Difference) :=
  let lookup := observed v (LocalCPrepare.start v order c) o (clock c.key c.val) delta
  let body := seq (setup v) (watchedBody v rev (count c.key c.val))
  seq (seq lookup body) (cleanup v c.key c.val true)

def Recovered (v : Visible) (p : Policy) (m : Memory) (f g : Files)
    (order : List (Fin 4)) (o : Order) (rev : Bool) (c : Command) (delta : Difference) :=
  LocalCCleanupText.Source ∧ LocalCAppendText.Source ∧
  Checked v p m f g (original v order o rev c) (measured v order o rev c delta)
    (fun z => Outcome v z c.key c.val ∧ Static v z ∧ Same m z 4384 16 ∧
      LocalCArena.Allocations z c.key c.val ∧ ∃ t h es,
      Eval p (prefixCode v order o rev c) m f () t h es ∧
      ∀ i, i < count c.key c.val → Same t z (event i) 32)

variable {v : Visible} {m : Memory} {f g : Files} {order : List (Fin 4)}
  {key val : List Byte} {rows : Nat} {delta : Difference}

theorem firstRefusal (p : Policy) (o : Order) (rev : Bool) (io : matchesFiles f g)
    (fresh : g 5 = LocalStdioEffects.initial 5) (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (init : Initial v m) (grant : Spare v m) (perm : order.Perm [0,1,2,3])
    (good : Valid ⟨rows,1,1,key,val⟩) :
    Recovered v p m f g order o rev ⟨rows,1,1,key,val⟩ delta := by
  obtain ⟨text,src,lookup,add,_,t,h,_,es,⟨counters,kept,alloc,live,_,_,denied,_⟩,same,raw,ran⟩ :=
    ready p o rev io fresh different init grant perm good
  obtain ⟨more,z,r,w,_,result,stat,fixed,history,files,left,right⟩ :=
    cleaned p same denied counters.row counters.drops live
  have inserted := joinInserts add more
  have completed := joinEval ran right
  exact ⟨LocalCCleanupText.source,text,src,lookup,inserted,necessary inserted completed,
    z,r,w,_,⟨result,stat,kept.trans fixed,alloc.keep history,t,h,es,raw,history⟩,
    files,joinEval raw left,completed⟩

run_cmd do
  checkNativeProofAxioms ``firstRefusal

end NativeProof.LocalCCleanup
