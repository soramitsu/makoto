import LifetimeRun
import LifetimeStores

/-!
Execute the call at word 219 of the bounded caller. Require return to
the next word before the four stores can use the now dead vector
headers and scratch space. Recover the previous Released contract
from the execution and the narrower external free contract.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Lifetime
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 12288
set_option maxHeartbeats 1600000
set_option format.width 200

open DeltaStream (Report)
attribute [local irreducible] run Image.dispatch stores

def entry (x : Regs) (o : Report) (lr : Word) : Regs :=
  Bridge.Exit.put (Bridge.beforeDrop x o) 30 lr

private def atSite (dest slide : Word) (f : Primitive) (x : Regs) (o : Report)
    (m : Memory) (site : Option (Word × Word)) : Option (Return × List Word) := do
  let (target,lr) ← site
  if target = dest then run slide f (entry x o lr) m else none

def call (slide : Word) (f : Primitive) (x : Regs) (o : Report) (m : Memory) :=
  atSite (slide + 0x10000180c) slide f x o m (Image.dispatch slide)

theorem linked (slide : Word) (f : Primitive) (x : Regs) (o : Report) (m : Memory) :
    call slide f x o m = run slide f (entry x o (slide + 0x100001028)) m := by
  have eq (dst lr : Word) (site : Option (Word × Word)) (h : site = some (dst,lr)) :
      atSite dst slide f x o m site = run slide f (entry x o lr) m := by
    rw [atSite,h]
    simp only [Option.bind_eq_bind,Option.bind_some,if_true]
  exact eq _ _ _ (Image.linked slide)

def after (z : Return) : Bridge.Release := fun _ _ =>
  (z.cpu.x,stores z.cpu.x z.cpu.mem)

variable {x : Regs} {m : Memory} {v : Vectors} {b : Bases} {o : Report}
  {f : Primitive} {slide lr : Word} {z : Return}

theorem ready (s : Bridge.State (Bridge.Init.sp x) v b m o.totals) (lr : Word) :
    Input (entry x o lr) m v b :=
  by
    refine ⟨Nat.le_trans (by decide) s.layout.room,s.space,?_,s.header⟩
    change (Bridge.Init.sp x).toNat ≤ (Bridge.columns (Bridge.Init.sp x)).toNat ∧
      (Bridge.columns (Bridge.Init.sp x)).toNat + 192 ≤ (Bridge.Init.sp x).toNat + 768
    rw [Bridge.columns,s.layout.position (by decide)]
    omega

theorem preserved (s : Bridge.State (Bridge.Init.sp x) v b m o.totals)
    (ret : Returned (entry x o lr) m z) {k : Nat} (hk : k < 768) (away : k < 224 ∨ 672 ≤ k) :
    stores z.cpu.x z.cpu.mem (offset (Bridge.Init.sp x) k) = m (offset (Bridge.Init.sp x) k) := by
  have sp : z.cpu.x 31 = Bridge.Init.sp x := ret.bank 31 (.inr rfl)
  have layout : Bridge.Layout (z.cpu.x 31) v b := sp.symm ▸ s.layout
  have keep := untouched layout z.cpu.mem hk away
  rw [sp] at keep
  refine keep.trans (ret.kept _ ?_ ?_)
  · change (Bridge.Init.sp x).toNat ≤ _
    rw [s.layout.position hk]
    omega
  · change _ < (Bridge.Init.sp x).toNat + 768
    rw [s.layout.position hk]
    omega

theorem returned (s : Bridge.State (Bridge.Init.sp x) v b m o.totals)
    (ret : Returned (entry x o lr) m z) : Bridge.Released x (after z) o m := by
  constructor
  · intro y i hi
    change z.cpu.x i = Bridge.beforeDrop x o i
    rw [ret.bank i (by omega),entry,Bridge.Exit.put,if_neg (by simp; omega)]
  · intro i hi
    change stores z.cpu.x z.cpu.mem (offset (Bridge.record (Bridge.Init.sp x)) i) = _
    have addr : offset (Bridge.record (Bridge.Init.sp x)) i =
        offset (Bridge.Init.sp x) (128+i) := by
      simp [Bridge.record,offset,BitVec.add_assoc,BitVec.ofNat_add]
    rw [addr]
    exact preserved s ret (by omega) (by omega)
  · intro i hi
    exact preserved s ret (by omega) (by omega)

theorem released (s : Bridge.State (Bridge.Init.sp x) v b m o.totals)
    (free : External f (Bridge.Init.sp x) (owned v b)) (aligned : slide.toNat % 4096 = 0) :
    ∃ z, call slide f x o m = some (z,owned v b) ∧ z.pc = slide + 0x100001028 ∧
      Bridge.Released x (after z) o m := by
  obtain ⟨r,done,post⟩ := executed (ready (x := x) (o := o) s (slide + 0x100001028)) free aligned
  rw [linked]
  exact ⟨r,done,post.pc,returned s post⟩

#print axioms linked
#print axioms ready
#print axioms preserved
#print axioms returned
#print axioms released
end NiuePay.A64.Deferred.Capture.Projection.Lifetime
