import BridgeTuple
import BridgeInit

/-!
The successful bounded caller continues at word 228 after drop and
the final assertion. The ledger and the prologue's saved registers
must survive those intervening operations. Restore all six pairs
from the memory left by the tuple stores, including the last pair
which simultaneously increments SP by 96.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Bridge.Exit
open NiuePay.Batch ColumnMemory
open DescriptorMemory (Regs)
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
set_option format.width 400

private def addSP (k : Nat) := 0x91000000 + k*1024 + 31*32 + 31
private def pop (d b k : Nat) := 0xa8c00000 + k/8 * 32768 + b*1024 + 31*32 + d
private def ret (r : Nat) := 0xd65f0000 + 32*r

def tail : List Nat :=
  [addSP 672,pair true 29 30 31 80,pair true 20 19 31 64,pair true 22 21 31 48,
   pair true 24 23 31 32,pair true 26 25 31 16,pop 28 27 96,ret 30]

theorem matched : (Boundary.Image.caller.drop 228).take 20 = moves ++ tail ∧
    (Boundary.Image.caller.drop 240).take 8 = tail := by decide +kernel

structure Return where
  regs : Regs
  pc : Word
  mem : Memory

/-- Interpret the positive SP adjustment, five normal pairs, one
post-indexed pair based on SP, and RET through its encoded register. -/
def leave : List Nat → Regs → Memory → Option Return
  | [], _, _ => none
  | w :: rest, y, m =>
    let k := w / 1024 % 4096
    let a := w % 32
    let b := w / 1024 % 32
    let i := w / 32768 % 128
    let r := w / 32 % 32
    let ok := i < 64 && a != 31 && b != 31 && a != b
    if w == addSP k then leave rest (put y 31 (offset (y 31) k)) m
    else if ok && w == pair true a b 31 (8*i) then do
      let u ← read64 m (offset (y 31) (8*i))
      let v ← read64 m (offset (y 31) (8*i+8))
      leave rest (loadPair y a b u v) m
    else if ok && w == pop a b (8*i) then do
      let u ← read64 m (offset (y 31) 0)
      let v ← read64 m (offset (y 31) 8)
      leave rest (put (loadPair y a b u v) 31 (offset (y 31) (8*i))) m
    else if r != 31 && w == ret r && rest.isEmpty then some ⟨y,y r,m⟩
    else none

def run (words : List Nat) (y : Regs) (m : Memory) : Option Return := do
  let (z,post) ← move (words.take 12) y m
  leave (words.drop 12) z post

private theorem split (y : Regs) (m : Memory) :
    run (moves ++ tail) y m = (move moves y m).bind (fun z => leave tail z.1 z.2) := by rfl

private theorem decode (y : Regs) (m : Memory) :
    leave tail y m = (do
      let base := offset (y 31) 672
      let fp ← read64 m (offset base 80)
      let lr ← read64 m (offset base 88)
      let x20 ← read64 m (offset base 64)
      let x19 ← read64 m (offset base 72)
      let x22 ← read64 m (offset base 48)
      let x21 ← read64 m (offset base 56)
      let x24 ← read64 m (offset base 32)
      let x23 ← read64 m (offset base 40)
      let x26 ← read64 m (offset base 16)
      let x25 ← read64 m (offset base 24)
      let x28 ← read64 m (offset base 0)
      let x27 ← read64 m (offset base 8)
      let z := loadPair (put y 31 base) 29 30 fp lr
      let z := loadPair z 20 19 x20 x19
      let z := loadPair z 22 21 x22 x21
      let z := loadPair z 24 23 x24 x23
      let z := loadPair z 26 25 x26 x25
      let z := loadPair z 28 27 x28 x27
      return ⟨put z 31 (offset base 96),lr,m⟩) := by rfl

variable {x y : Regs} {m post : Memory} {s : Totals} {v : Vectors} {b : Bases}

theorem saves (layout : Layout (Init.sp x) v b) (initial : Memory)
    (out : RecordMemory.Valid (x 8))
    (apart : (Region.mk (Init.sp x) 768).separate (totalsArea (x 8)))
    (same : ∀ i, i < 96 → post (offset (Init.sp x) (672+i)) =
      Init.start x initial (offset (Init.sp x) (672+i)))
    (t : Totals) (i : Nat) (hi : i < 12) :
    read64 (output post (x 8) t) (offset (Init.sp x) (672 + 8*i)) = some (x (Init.saveReg i)) := by
  have clean := (written out post t).2.2
  let p := offset (Init.sp x) (672 + 8*i)
  have bytes (j : Nat) (hj : j < 8) :
      output post (x 8) t (offset p j) = Init.start x initial (offset p j) := by
    have loc : offset p j = offset (Init.sp x) (672 + (8*i + j)) := by
      simp [p,offset,BitVec.ofNat_add,BitVec.add_assoc]
    rw [loc,clean _ ?_,same _ (by omega)]
    change ¬((x 8).toNat ≤ _ ∧ _ < (x 8).toNat + 96)
    change (Init.sp x).toNat + 768 ≤ (x 8).toNat ∨ (x 8).toNat + 96 ≤ (Init.sp x).toNat at apart
    rw [layout.position (by omega)]
    omega
  refine Eq.trans ?_ (Init.saved layout initial i hi)
  change read64 _ p = read64 _ p
  unfold read64
  rw [bytes 0 (by decide),bytes 1 (by decide),bytes 2 (by decide),bytes 3 (by decide),
    bytes 4 (by decide),bytes 5 (by decide),bytes 6 (by decide),bytes 7 (by decide)]

theorem restore (stack : y 31 = Init.sp x)
    (loaded : ∀ i, i < 12 →
      read64 m (offset (Init.sp x) (672 + 8*i)) = some (x (Init.saveReg i))) :
    ∃ z, leave tail y m = some z ∧ z.regs 31 = x 31 ∧ z.pc = x 30 ∧
      (∀ r, 19 ≤ r → r ≤ 30 → z.regs r = x r) ∧ z.mem = m := by
  have get (i : Nat) (hi : i < 12) :
      read64 m (offset (offset (y 31) 672) (8*i)) = some (x (Init.saveReg i)) := by
    rw [stack,← loaded i hi]
    simp [offset,BitVec.ofNat_add,BitVec.add_assoc]
  have top : offset (offset (y 31) 672) 96 = x 31 := by
    rw [stack]
    change x 31 - 96 - 672 + 672 + 96 = x 31
    rw [BitVec.sub_add_cancel,BitVec.sub_add_cancel]
  rw [decode]
  dsimp only
  rw [get 10 (by decide),get 11 (by decide),get 8 (by decide),get 9 (by decide),
    get 6 (by decide),get 7 (by decide),get 4 (by decide),get 5 (by decide),
    get 2 (by decide),get 3 (by decide),get 0 (by decide),get 1 (by decide),top]
  refine ⟨_,rfl,rfl,rfl,?_,rfl⟩
  intro r lo hi
  have cases : r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨
      r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 ∨ r = 29 ∨ r = 30 := by omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> rfl

theorem result (h : State (Init.sp x) v b m s) (initial : Memory)
    (out : RecordMemory.Valid (x 8))
    (apart : (Region.mk (Init.sp x) 768).separate (totalsArea (x 8)))
    (stack : y 31 = Init.sp x) (dest : y 20 = x 8)
    (ledger : ∀ i, i < 96 → post (offset (record (Init.sp x)) i) = m (offset (record (Init.sp x)) i))
    (saved : ∀ i, i < 96 → post (offset (Init.sp x) (672+i)) =
      Init.start x initial (offset (Init.sp x) (672+i))) :
    ∃ z, run ((Boundary.Image.caller.drop 228).take 20) y post = some z ∧
      z.regs 31 = x 31 ∧ z.pc = x 30 ∧ (∀ r, 19 ≤ r → r ≤ 30 → z.regs r = x r) ∧
      RecordMemory.Represents z.mem (x 8) (ClosureFrame.tuple s) ∧
      ClosureFrame.readTuple z.mem (x 8) = some s ∧
      ∀ q, ¬(totalsArea (x 8)).contains q → z.mem q = post q := by
  have rep : RecordMemory.Represents post (record (y 31)) s := by
    rw [stack]
    exact ⟨h.ledger.toValid,fun i hi => (ledger i hi).trans (h.ledger.bytes i hi)⟩
  obtain ⟨u,done,sp⟩ := pack rep
  obtain ⟨z,last,top,pc,regs,result⟩ := restore (sp.trans stack) (saves h.layout initial out apart saved s)
  refine ⟨z,?_,top,pc,regs,?_⟩
  · rw [matched.1,split,done,Option.bind_some,dest]
    exact last
  · rw [result]
    exact written out post s

#print axioms matched
#print axioms saves
#print axioms restore
#print axioms result
end NiuePay.A64.Deferred.Capture.Projection.Bridge.Exit
