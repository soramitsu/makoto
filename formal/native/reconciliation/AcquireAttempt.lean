import AcquireGrowResult
import AcquireDispatch
import AcquireImage

/-!
Model one reservation in the order used by scratch. Check the
helper destination, the three live arguments and the actual words
read back from the 24-byte result. A null pointer never commits.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Acquire
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 12288
set_option maxHeartbeats 1800000
set_option format.width 200

abbrev Effects := Nat → Memory → Memory
abbrev Outcome := Memory × Option (Word × Word)

-- The allocator can modify memory, including the new payload, but not
-- the current reservation frame or the live part of its caller.
def Protect (x : Regs) (m z : Memory) :=
  ∀ q : Word, (home x).toNat ≤ q.toNat → q.toNat < (x 31).toNat → z q = m q

def Preserves (x : Regs) (effect : Effects) :=
  ∀ i, i < 8 → ∀ m, Protect x m (effect i m)

def target (slide : Word) (c : Nat) : Option Word := do
  let (dst,_) ← Image.invoke slide Image.scratchWords Image.scratchBase (Image.site c)
  if c = 4 then
    if dst = slide + BitVec.ofNat 64 Image.reserveBase then
      let (next,_) ← Image.invoke slide Image.reserveWords Image.reserveBase 24
      return next
    else none
  else return dst

theorem direct (slide : Word) {k : Nat} (hk : k < 8) :
    target slide k = some (slide + BitVec.ofNat 64 finishBase) := by
  rw [target,Image.calls slide hk]
  simp only [Option.bind_eq_bind,Option.bind_some,Image.callee]
  split
  · rw [if_pos rfl,Image.reserveCall]; rfl
  · rfl

def attempt (x : Regs) (slide : Word) (b : Bases) (effect : Effects)
    (n k : Nat) (m : Memory) : Option Outcome := do
  let args ← argumentsAt m (cells x) n k
  let dst ← target slide k
  if args = (0,alignedWord k,BitVec.ofNat 64 n) ∧ dst = slide + BitVec.ofNat 64 finishBase then
    let r ← grow n k (b k)
    let z := publish (effect k m) (temporary x k) r
    let out ← decode z (temporary x k)
    match unpack k out with
    | some err => return (z,some err)
    | none => return (commit z (cells x) k args.2.2 out.2.1,none)
  else none

variable {x : Regs} {m : Memory} {b : Bases} {n k : Nat} {effect : Effects}

theorem evaluated (room : Room x) (h : Grid m (cells x) n k b)
    (pos : 0 < n) (bound : n ≤ 65535) (hk : k < 8) (slide : Word) (effect : Effects) :
    let z := publish (effect k m) (temporary x k)
      (if b k = 0 then (1,alignedWord k,request n k) else (0,b k,request n k))
    attempt x slide b effect n k m =
      some (if b k = 0 then (z,some (alignedWord k,request n k))
            else (commit z (cells x) k (BitVec.ofNat 64 n) (b k),none)) := by
  rw [attempt,argumentsReady h pos bound hk,direct slide hk]
  simp only [Option.bind_eq_bind,Option.bind_some, and_self,if_true,
    grown pos bound hk, readback (room.buffer k).1]
  by_cases e : b k = 0
  · simp only [if_pos e]
    have got := unpacks n k
    unfold alignedWord request at got
    rw [got]
    rfl
  · simp only [if_neg e,normal]
    rfl

theorem retained (room : Room x) (h : Grid m (cells x) n k b)
    (pres : Preserves x effect) (hk : k < 8) (r : Word × Word × Word) :
    let z := publish (effect k m) (temporary x k) r
    Grid z (cells x) n k b ∧ Frame x m z := by
  obtain ⟨fit,top,sep⟩ := room.buffer k
  obtain ⟨base,a,_⟩ := room.header
  have high := room.top.1
  constructor
  · apply h.same
    intro i hi
    rw [spared fit _ _ (by rw [addr (by omega)]; omega)]
    apply pres k hk
    all_goals rw [addr (by omega)]; omega
  · intro q lo hi
    exact (spared fit _ _ (.inr (by omega))).trans (pres k hk m q (by omega) hi)

#print axioms direct
#print axioms evaluated
#print axioms retained
end NiuePay.A64.Deferred.Capture.Projection.Acquire
