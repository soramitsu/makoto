import AcquireFrame
import AcquireImageInit
import AcquireRestore

/-!
Connect the entry register and memory models to the scratch saves.
The outer ledger remains below the result slot on either branch.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Acquire
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 12288
set_option maxHeartbeats 1800000
set_option format.width 200

def base (x : Regs) (slide : Word) (a : Memory) :=
  Lifetime.Failure.setupFrame (incoming x slide) (Bridge.Init.start x a)

def beginAt (x : Regs) (slide : Word) (a : Memory) :=
  Image.setupMemory ((Image.scratchWords.drop 6).take 15) (home x) (base x slide a)

def prepare (x : Regs) : Word :=
  let limit := (65535 : Word)
  if x 1 < limit then x 1 else limit

theorem caller : (Boundary.Image.caller.drop 16).take 5 =
    [0x52800000 + 65535*32 + 8,0xeb08003f,0x9a883021,
     0x91000000 + 416*1024 + 31*32,0x94000000 + (Image.scratchBase-0x100000d08)/4] :=
  by decide +kernel

theorem capped (x : Regs) : prepare x = BitVec.ofNat 64 (requested x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (limit x) (by decide))]
  change (if x 1 < (65535 : Word) then x 1 else 65535).toNat = min 65535 (x 1).toNat
  have z : (65535 : Word).toNat = 65535 := rfl
  split
  · rename_i h
    rw [BitVec.lt_def,z] at h
    omega
  · rename_i h
    rw [BitVec.lt_def,z] at h
    omega

variable {x : Regs} {a m : Memory} {slide : Word}

theorem begun (r : Room x) (slide : Word) (a : Memory) (n : Nat) (b : Bases) :
    ∃ m, beginAt x slide a = some m ∧ Grid m (cells x) n 0 b ∧ Frame x (base x slide a) m := by
  rw [beginAt,Image.initialized]
  exact ⟨_,rfl,fresh r.header.2.1 _ _ _,Frame.init r _⟩

theorem Frame.saves (h : Frame x (base x slide a) m) (r : Room x) :
    Lifetime.Failure.Preserved (incoming x slide) (localRegs x slide) (Bridge.Init.start x a) m := by
  intro i hi
  have top := r.top.1
  have fit := r.localFit
  change m (offset (home x) (224+i)) = base x slide a (offset (home x) (224+i))
  apply h
  all_goals rw [addr (by omega)]; omega

theorem Frame.caller (h : Frame x (base x slide a) m) (r : Room x) {q : Word}
    (lo : (Bridge.Init.sp x).toNat ≤ q.toNat) (hi : q.toNat < (x 31).toNat) :
    m q = Bridge.Init.start x a q := by
  have top := r.top.2.2.2
  have fit := r.localFit
  refine (h q (by omega) hi).trans ?_
  apply kept
  all_goals change (home x).toNat + 288 ≤ _; omega

theorem Frame.ledger (h : Frame x (base x slide a) m) (r : Room x) {q : Word}
    (hit : (totalsArea (Bridge.record (Bridge.Init.sp x))).contains q) :
    m q = Bridge.Init.start x a q := by
  have top := r.top
  have fit := r.localFit
  change (offset (Bridge.Init.sp x) 128).toNat ≤ q.toNat ∧
    q.toNat < (offset (Bridge.Init.sp x) 128).toNat + 96 at hit
  rw [addr (by omega)] at hit
  exact h.caller r (by omega) (by omega)

#print axioms caller
#print axioms capped
#print axioms begun
#print axioms Frame.saves
#print axioms Frame.caller
#print axioms Frame.ledger
end NiuePay.A64.Deferred.Capture.Projection.Acquire
