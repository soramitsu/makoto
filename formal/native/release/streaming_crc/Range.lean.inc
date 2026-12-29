import Makoto.Crc64Fold
import Lean
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
@0@
@1@
@2@
namespace Norito.Release.StreamingRange
open Makoto.Crc64 Makoto.Crc64Fold
def raw : List Nat := [@3@]
def plan : Plan := ⟨@4@⟩
theorem decoded : decodePlan @5@ raw = some plan := by decide +kernel
def table : List Word := [@6@]
theorem tableExact : ∀ i : Fin 16, table[i.val]?.getD 0 = advance 4 (BitVec.ofNat 64 i.val) := by decide +kernel
def Loader (slide : Nat) (m : Mem) := slide%4096=0 ∧ slide+plan.table+128≤2^64 ∧
  ∀ i : Fin 16, m.word (slide+plan.table+8*i.val) = table[i.val]?.getD 0
theorem linkedRange (slide : Nat) (m : Mem) (a : Args) (ptr len : Nat) (loaded : Loader slide m)
    (desc : a.descriptor.toNat+16≤2^64) (data : (m.word a.descriptor.toNat).toNat=ptr)
    (length : (m.word (a.descriptor.toNat+8)).toNat=len) (fit : ptr+len<2^64) :
    decodePlan @5@ raw = some plan ∧ ∃ r, Run plan m slide a (charge a len) r ∧ correctReply a m ptr len r ∧
      ∀ access ∈ r.reads, Allowed a.descriptor.toNat (ptr+a.start.toNat) (ptr+a.stop.toNat) (slide+plan.table) access :=
  ⟨decoded,total plan slide m a ptr len desc data length fit loaded.2.1 (fun i => (loaded.2.2 i).trans (tableExact i))⟩
def demo (tab : List Word) : Mem := ⟨fun _ => 0, fun p => tab[p/8]?.getD 0⟩
def initial : Cpu := ⟨fun r => if r=11 then 15 else 0,[]⟩
theorem changedTable : (pass (demo table) initial).x 8 = bitFinal 0 0 ∧
    (pass (demo (table.set 15 ((table[15]?.getD 0) ^^^ 1))) initial).x 8 ≠ bitFinal 0 0 := by decide +kernel
theorem rejectChangedBounds : decodePlan @5@ (raw.set 7 @7@) = none := by decide +kernel
theorem rejectFrozenCounter : decodePlan @5@ (raw.set 25 @8@) = none := by decide +kernel
end Norito.Release.StreamingRange
open Lean in
run_cmd do
  for n in [``Norito.Release.StreamingRange.linkedRange,``Norito.Release.StreamingRange.consumeCorrect] do
    for a in ← collectAxioms n do
      unless [``propext,``Quot.sound,``Classical.choice].contains a do throwError "unexpected dependency {a}"
#print axioms Norito.Release.StreamingRange.linkedRange
#print axioms Norito.Release.StreamingRange.consumeCorrect
