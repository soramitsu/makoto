import AcquireUpdate
import AcquireHeap

/-!
Derive both result addresses from entry SP. The fifth request calls a
64-byte helper whose return triple begins eight bytes above its SP.
Other requests use the last 24 bytes before the scratch register bank.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Acquire
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 12288
set_option maxHeartbeats 1800000
set_option format.width 200

structure Room (x : Regs) : Prop where
  space : 1200 ≤ (x 31).toNat
  aligned : (x 31).toNat % 16 = 0

def home (x : Regs) := Bridge.Init.sp x - 288
def cells (x : Regs) := offset (home x) 8
def resultSlot (x : Regs) := Bridge.receipt (Bridge.Init.sp x)
def temporary (x : Regs) (k : Nat) := if k = 4 then home x - 56 else offset (home x) 200

def incoming (x : Regs) (slide : Word) : Regs := fun i =>
  if i = 30 then slide + 0x100000d0c else if i = 0 then resultSlot x
  else if i = 1 then BitVec.ofNat 64 (requested x) else Bridge.Init.bank x i

def localRegs (x : Regs) (slide : Word) : Regs :=
  fun i => if i = 31 then home x else incoming x slide i

def Frame (x : Regs) (m z : Memory) :=
  ∀ q : Word, (home x).toNat + 224 ≤ q.toNat → q.toNat < (x 31).toNat → z q = m q

variable {x : Regs} {m z u : Memory} {n k : Nat}

theorem Room.top (r : Room x) :
    (home x).toNat + 1056 = (x 31).toNat ∧ 144 ≤ (home x).toNat ∧
    (home x).toNat % 16 = 0 ∧ (home x).toNat + 288 = (Bridge.Init.sp x).toNat := by
  have sz := r.space
  obtain ⟨h,b,a⟩ := Bridge.Init.stack x (by omega) r.aligned
  have le : (288 : Word) ≤ Bridge.Init.sp x :=
    BitVec.le_def.mpr (show 288 ≤ (Bridge.Init.sp x).toNat by omega)
  rw [home,BitVec.toNat_sub_of_le le,show (288 : Word).toNat = 288 by rfl]
  omega

theorem Room.localFit (r : Room x) : (home x).toNat + 1056 ≤ 2^64 :=
  r.top.1 ▸ Nat.le_of_lt (x 31).isLt

theorem Room.header (r : Room x) : (cells x).toNat = (home x).toNat + 8 ∧
    (cells x).toNat + 192 ≤ 2^64 ∧ (cells x).toNat % 8 = 0 := by
  have fit := r.localFit
  have a := r.top.2.2.1
  rw [cells,addr (by omega)]
  omega

theorem Room.output (r : Room x) : (resultSlot x).toNat = (home x).toNat + 704 ∧
    (resultSlot x).toNat + 192 ≤ 2^64 ∧ (resultSlot x).toNat % 8 = 0 := by
  have fit := r.localFit
  obtain ⟨_,_,a,top⟩ := r.top
  rw [resultSlot,Bridge.receipt,addr (by omega)]
  omega

theorem Room.buffer (r : Room x) (k : Nat) :
    (temporary x k).toNat + 24 ≤ 2^64 ∧
    (temporary x k).toNat + 24 ≤ (home x).toNat + 224 ∧
    ((temporary x k).toNat + 24 ≤ (cells x).toNat ∨
      (cells x).toNat + 192 ≤ (temporary x k).toNat) := by
  have fit := r.localFit
  have a := r.top.2.1
  have h := r.header.1
  unfold temporary
  split
  · have le : (56 : Word) ≤ home x :=
      BitVec.le_def.mpr (show 56 ≤ (home x).toNat by omega)
    rw [BitVec.toNat_sub_of_le le,show (56 : Word).toNat = 56 by rfl]
    omega
  · rw [addr (by omega)]
    omega

theorem linked (x : Regs) (slide : Word) :
    incoming x slide 31 = Bridge.Init.sp x ∧ incoming x slide 30 = slide + 0x100000d0c ∧
    incoming x slide 19 = Bridge.columns (Bridge.Init.sp x) ∧
    localRegs x slide 31 = incoming x slide 31 - 288 ∧
    localRegs x slide 0 = Bridge.receipt (offset (localRegs x slide 31) 288) := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  change Bridge.receipt (Bridge.Init.sp x) = Bridge.receipt ((Bridge.Init.sp x - 288) + 288)
  rw [BitVec.sub_add_cancel]

theorem Frame.then (a : Frame x m z) (b : Frame x z u) : Frame x m u :=
  fun q lo hi => (b q lo hi).trans (a q lo hi)

theorem Frame.init (r : Room x) (m : Memory) :
    Frame x m (Acquire.init m (cells x) 8) := by
  intro q lo _
  have := r.header.1
  exact initOutside r.header.2.1 (.inr (by omega)) _ (by decide)

theorem Frame.commit (r : Room x) (m : Memory) (hk : k < 8) (size ptr : Word) :
    Frame x m (Acquire.commit m (cells x) k size ptr) := by
  intro q lo _
  have := r.header.1
  exact commitOutside r.header.2.1 hk (.inr (by omega)) _ _ _

#print axioms Room.top
#print axioms Room.localFit
#print axioms Room.header
#print axioms Room.output
#print axioms Room.buffer
#print axioms linked
#print axioms Frame.then
#print axioms Frame.init
#print axioms Frame.commit
end NiuePay.A64.Deferred.Capture.Projection.Acquire
