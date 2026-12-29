import CrcCopyVector
import CrcCopyMemory
namespace CrcBytes
open Norito.Release.CrcSlot Norito.Release.CrcCopy
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536
set_option linter.unusedSimpArgs false
def credit : Nat → Nat
@0@  | _ => 0
def code : Nat → Option (List Nat × Transfer)
@1@  | _ => none
def qualified (p : Nat) (raw : List Nat) (io : Transfer) (e : Nat) (ops : List Op) :=
  transfer p raw = some io ∧ project p raw = some ops ∧ e=p+raw.length ∧
    ∀ (n : Int) (s : St) (h : Nat → Int), CrcVector.inv p n s →
      contiguous (credit p) io.writes = some (io.advance+credit (next e s h ops)) ∧
      (advance s h ops).used = s.used+io.advance ∧
      s.used+(io.advance+credit (next e s h ops)) ≤ n
@2@theorem admits {p e ops raw io} (src : code p = some (raw,io))
    (dst : CrcVector.body p = some (e,ops)) : qualified p raw io e ops := by
  have known : @3@ := by unfold code at src; split at src <;> simp_all
  rcases known with @4@
@5@inductive Run (orig : Mem) (src dst n stack stackSize : Int) : Nat → St → Mem → Prop where
  | entry (s : St) (m : Mem)
      (count : CrcVector.Run n @6@ s)
      (initial : Good orig m src dst n stack stackSize s.used) : Run orig src dst n stack stackSize @6@ s m
  | step (prior : Run orig src dst n stack stackSize p s m)
      (rawWords : code p = some (raw,io)) (countBlock : CrcVector.body p = some (e,ops))
      (h : Nat → Int) : Run orig src dst n stack stackSize (next e s h ops)
        (advance s h ops) (writeAll m src dst s.used io.writes)
theorem invariant {orig src dst n stack stackSize p s m} (run : Run orig src dst n stack stackSize p s m)
    (apart : src+n ≤ dst ∨ dst+n ≤ src) :
    CrcVector.Run n p s ∧ Good orig m src dst n stack stackSize (s.used+credit p) := by
  induction run with
  | entry s m counts initial => exact ⟨counts,by simpa [credit] using initial⟩
  | step prior rawWords countBlock h ih =>
    obtain ⟨counts,copied⟩ := ih
    have checked := admits rawWords countBlock
    have facts := checked.2.2.2 _ _ h (CrcVector.invariant counts)
    refine ⟨.step counts countBlock h,?_⟩
    rw [facts.2.1,Int.add_assoc,← Int.natCast_add]
    apply grow copied apart (CrcVector.invariant counts).1 facts.1 facts.2.2
theorem exit {orig src dst n stack stackSize s m} (run : Run orig src dst n stack stackSize @7@ s m)
    (apart : src+n ≤ dst ∨ dst+n ≤ src) :
    Good orig m src dst n stack stackSize s.used ∧ 0 ≤ s.left ∧ s.left < 16 ∧ s.used+s.left=n := by
  obtain ⟨counts,copied⟩ := invariant run apart
  exact ⟨by simpa [credit] using copied,CrcVector.residual counts⟩
#print axioms invariant
#print axioms exit
end CrcBytes
