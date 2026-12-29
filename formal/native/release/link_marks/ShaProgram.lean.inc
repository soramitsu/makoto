import ShaSegments
import ShaPath
open Norito.Release.ShaSlot Norito.Release.StoreEffects
namespace ShaSlot@0@
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def insns : Array Nat := #@1@
def lift (ws : Array Nat) := (ws.toList.zipIdx.mapM (fun (w,i) => decodeOp i w)).map List.toArray
def missing : Op := ⟨.forget [],.ret,none⟩
def program : Array Op := #[@2@]
theorem decoded : lift insns = some program := by decide +kernel
def changed := program.set! @3@ ((decodeOp @3@ @4@).getD missing)
theorem changedDecoded : lift (insns.set! @3@ @4@) = some changed := by decide +kernel
@5@end ShaSlot@0@
