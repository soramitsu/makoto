import LifetimeStack
import LifetimeImage

/-!
Decode the destructor's two STPs, frame setup and both pairs of LDPs
from the linked image. The last column either retains its pointer in
X0 for the tail call or returns via the reloaded X30.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Lifetime.Stack
open NiuePay.Batch ColumnMemory
open DescriptorMemory (Regs)
open Bridge.Exit (loadPair)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option format.width 400

private def first (w : Nat) := w % 32
private def second (w : Nat) := w / 1024 % 32
private def imm (w : Nat) := w / 32768 % 128

/-- Restrict pairs to distinct general registers with SP as base. -/
private def pair (op w : Nat) :=
  w / 0x400000 == op / 0x400000 && w / 32 % 32 == 31 &&
    first w != 31 && second w != 31 && first w != second w

private def store (w : Nat) (x : Regs) (p : Word) (k : Nat) (m : Memory) :=
  let low := write64 m (offset p k) (x (first w))
  write64 low (offset p (k+8)) (x (second w))

/-- Negative pre-indexed STP followed by a nonnegative offset STP,
immediate ADD from SP, and MOV between general registers. -/
def prologue (code : List Nat) (x : Regs) (m : Memory) : Option (Regs × Memory) :=
  match code with
  | [a,b,c,d] =>
    let k := c / 1024 % 4096
    let r := d / 65536 % 32
    if pair 0xa9800000 a && imm a ≥ 64 && pair 0xa9000000 b && imm b < 64 &&
        c == 0x91000000 + k*1024 + 31*32 + first c && first c != 31 &&
        d == 0xaa0003e0 + r*65536 + first d && r != 31 && first d != 31 then
      let sp := x 31 - BitVec.ofNat 64 ((128-imm a)*8)
      let y := Bridge.Exit.put x 31 sp
      let z := Bridge.Exit.put y (first c) (offset sp k)
      some (Bridge.Exit.put z (first d) (z r),
        store b y sp (imm b*8) (store a x sp 0 m))
    else none
  | _ => none

/-- Nonnegative offset LDP then nonnegative post-indexed LDP. -/
def epilogue (code : List Nat) (y : Regs) (m : Memory) : Option Regs :=
  match code with
  | [a,b] => do
    if pair 0xa9400000 a && imm a < 64 && pair 0xa8c00000 b && imm b < 64 then
      let u ← read64 m (offset (y 31) (imm a*8))
      let v ← read64 m (offset (y 31) (imm a*8+8))
      let s ← read64 m (offset (y 31) 0)
      let t ← read64 m (offset (y 31) 8)
      let z := loadPair y (first a) (second a) u v
      return Bridge.Exit.put (loadPair z (first b) (second b) s t) 31 (offset (y 31) (imm b*8))
    else none
  | _ => none

theorem setup (x : Regs) (m : Memory) :
    prologue (Image.words.take 4) x m = some (enter x,save x m) := by
  have bank : Bridge.Exit.put
      (Bridge.Exit.put (Bridge.Exit.put x 31 (x 31 - 32)) 29 (offset (x 31 - 32) 16))
      19 (x 0) = enter x := by
    funext i
    simp only [enter,Bridge.Exit.put,beq_iff_eq]
  rw [← bank]
  rfl

theorem exits (y : Regs) (m : Memory) :
    epilogue ((Image.words.drop 35).take 2) y m = restore y m ∧
    epilogue ((Image.words.drop 38).take 2) y m = restore y m := by
  exact ⟨rfl,rfl⟩

theorem direct (y : Regs) (m : Memory) :
    Bridge.Exit.leave (Image.words.drop 38) y m =
      (do
        let z ← restore y m
        return ⟨z,z 30,m⟩) := by
  simp only [restore,Option.bind_eq_bind,Option.bind_assoc]
  rfl

#print axioms setup
#print axioms exits
#print axioms direct
end NiuePay.A64.Deferred.Capture.Projection.Lifetime.Stack
