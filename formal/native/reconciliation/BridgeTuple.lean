import BridgeMemory
import BoundaryImage
import ClosureFrame

/-!
Successful bounded return, words 228 through 239. The six LDPs
read the ledger at SP + 128 first. The six STPs write the Rust
tuple at X20. Its low limbs come first, and the counters move.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Bridge.Exit
open NiuePay.Batch ColumnMemory RecordMemory
open DescriptorMemory (Regs)
open ClosureFrame (tuple readTuple)
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
set_option format.width 400

def pair (load : Bool) (d b a k : Nat) :=
  (if load then 0xa9400000 else 0xa9000000) + k/8 * 32768 + b*1024 + a*32 + d

def moves : List Nat :=
  [pair true 8 9 31 128,pair true 10 11 31 144,pair true 12 13 31 160,
   pair true 14 15 31 176,pair true 17 16 31 192,pair true 1 0 31 208,
   pair false 10 9 20 0,pair false 12 11 20 16,pair false 14 13 20 32,
   pair false 8 15 20 64,pair false 16 17 20 48,pair false 0 1 20 80]

theorem marshaling : (Boundary.Image.caller.drop 228).take 12 = moves := by decide +kernel

def put (y : Regs) (i : Nat) (v : Word) : Regs :=
  fun r => if r == i then v else y r

def loadPair (y : Regs) (d b : Nat) (u v : Word) : Regs := put (put y d u) b v

/-- Only the observed nonnegative-offset 64-bit pair transfers.
A missing byte or an unsupported addressing mode ends the run. -/
def move : List Nat → Regs → Memory → Option (Regs × Memory)
  | [], y, m => some (y,m)
  | w :: tail, y, m =>
    let d := w % 32
    let a := w / 32 % 32
    let b := w / 1024 % 32
    let i := w / 32768 % 128
    let ok := i < 64 && d != 31 && b != 31
    if w / 0x400000 == 0xa9400000 / 0x400000 && ok && d != b then do
      let u ← read64 m (offset (y a) (8*i))
      let v ← read64 m (offset (y a) (8*i+8))
      move tail (loadPair y d b u v) m
    else if w / 0x400000 == 0xa9000000 / 0x400000 && ok then
      let left := write64 m (offset (y a) (8*i)) (y d)
      move tail y (write64 left (offset (y a) (8*i+8)) (y b))
    else none

private def order : List Nat := [0,8,16,24,32,40,64,72,48,56,80,88]
private theorem permutation : order.Perm slots := by decide

def output (m : Memory) (p : Word) (s : Totals) := writeFields m p (tuple s) order

private def loaded (y : Regs) (s : Totals) :=
  let y := loadPair y 8 9 s.m s.sh
  let y := loadPair y 10 11 s.sl s.ch
  let y := loadPair y 12 13 s.cl s.wh
  let y := loadPair y 14 15 s.wl s.p
  let y := loadPair y 17 16 s.qh s.ql
  loadPair y 1 0 s.ph s.pl

private theorem decode (y : Regs) (m : Memory) :
    move moves y m = (do
      let a ← read64 m (offset (y 31) 128)
      let sh ← read64 m (offset (y 31) 136)
      let sl ← read64 m (offset (y 31) 144)
      let ch ← read64 m (offset (y 31) 152)
      let cl ← read64 m (offset (y 31) 160)
      let wh ← read64 m (offset (y 31) 168)
      let wl ← read64 m (offset (y 31) 176)
      let p ← read64 m (offset (y 31) 184)
      let qh ← read64 m (offset (y 31) 192)
      let ql ← read64 m (offset (y 31) 200)
      let ph ← read64 m (offset (y 31) 208)
      let pl ← read64 m (offset (y 31) 216)
      let s : Totals := ⟨a,sh,sl,ch,cl,wh,wl,p,qh,ql,ph,pl⟩
      return (loaded y s,output m (y 20) s)) := by rfl

variable {p : Word} {m : Memory} {y : Regs} {s : Totals}

theorem pack (rep : RecordMemory.Represents m (record (y 31)) s) :
    ∃ u, move moves y m = some (u,output m (y 20) s) ∧ u 31 = y 31 := by
  have read (k : Nat) (hk : k ∈ slots) :
      read64 m (offset (y 31) (128+k)) = some (RecordMemory.field s k) := by
    rw [show offset (y 31) (128+k) = offset (record (y 31)) k by
      simp [record,offset,BitVec.ofNat_add,BitVec.add_assoc]]
    exact rep.wordAt hk
  refine ⟨loaded y s,?_,rfl⟩
  rw [decode]
  rw [read 0 (by decide),read 8 (by decide),read 16 (by decide),
    read 24 (by decide),read 32 (by decide),read 40 (by decide),read 48 (by decide),
    read 56 (by decide),read 64 (by decide),read 72 (by decide),read 80 (by decide),read 88 (by decide)]
  rfl

theorem written (valid : Valid p) (m : Memory) (s : Totals) :
    RecordMemory.Represents (output m p s) p (tuple s) ∧ readTuple (output m p s) p = some s ∧
      ∀ q, ¬(totalsArea p).contains q → output m p s q = m q := by
  obtain ⟨image,read,other⟩ := orderedWriteback valid m (tuple s) permutation
  refine ⟨image,?_,other⟩
  rw [readTuple,output,read]
  rfl

#print axioms marshaling
#print axioms pack
#print axioms written
end NiuePay.A64.Deferred.Capture.Projection.Bridge.Exit
