import LifetimeFailureFrame

/-!
Word 22 loads Q0 using X19, independently of the scalar discriminator
in X8. Use the restored column address and check both 64-bit limbs
at that address before following the reservation error branch.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Lifetime.Failure
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 12288
set_option maxHeartbeats 1600000
set_option format.width 200

theorem loadsError :
    Boundary.Image.caller[21]? = some (0xf9400000 + 416/8*1024 + 31*32 + 8) ∧
    Boundary.Image.caller[22]? = some (0x3cc00000 + 200*4096 + 19*32) ∧
    savedReg 5 = 19 := by decide +kernel

def reload (r : Bridge.Exit.Return) : Option (Word × Word × Word) := do
  let x8 ← read64 r.mem (offset (r.regs 31) 416)
  let lo ← read64 r.mem (offset (r.regs 19) 200)
  let hi ← read64 r.mem (offset (r.regs 19) 208)
  return (x8,lo,hi)

theorem observed {y x : Regs} {m a : Memory} {v : Vectors} {b : Bases} {k : Nat}
    {slide : Word} {f : Primitive} {s : Totals}
    (h : Partial y m v b k) (lo hi : Word)
    (free : External f (y 31) ((List.range k).map b)) (aligned : slide.toNat % 4096 = 0)
    (sp : y 31 = x 31 - 288) (lr : x 30 = slide + 0x100000d0c)
    (columns : x 19 = Bridge.columns (x 31)) (same : Preserved x y a m)
    (rep : RecordMemory.Represents m (Bridge.record (x 31)) s) :
    ∃ r ps, execute slide f y m lo hi = some (r,ps) ∧ ps = (List.range k).map b ∧
      ps.Nodup ∧ consume (owned v b) ps = some [] ∧ r.regs 31 = x 31 ∧
      r.pc = slide + 0x100000d0c ∧ reload r = some (-1,lo,hi) ∧
      Bridge.Edges.reserve r.mem (r.regs 31) = some 270 ∧
      RecordMemory.Represents r.mem (Bridge.record (r.regs 31)) s := by
  obtain ⟨r,ps,done,ids,once,empty,stack,pc,regs,err,low,high,ledger⟩ :=
    denied h lo hi free aligned sp lr same rep
  have head : r.regs 19 = Bridge.columns (x 31) :=
    (regs 5 (by decide)).trans columns
  have top : x 31 = offset (y 31) 288 := by rw [sp]; exact (BitVec.sub_add_cancel _ _).symm
  have tag : read64 r.mem (offset (r.regs 31) 416) = some (-1) := by
    unfold Bridge.Edges.reserve at err
    cases load : read64 r.mem (Bridge.receipt (r.regs 31)) with
    | none => rw [load] at err; cases err
    | some n =>
      have nmax : n.toNat = 2^64-1 := (Bridge.Edges.flag load).mp err
      exact congrArg some (show n = -1 from BitVec.eq_of_toNat_eq nmax)
  have addr : offset (r.regs 19) 200 = offset (y 31) 712 ∧
      offset (r.regs 19) 208 = offset (y 31) 720 := by
    rw [head,top,Bridge.columns]
    simp only [offset,BitVec.add_assoc]
    exact ⟨rfl,rfl⟩
  refine ⟨r,ps,done,ids,once,empty,stack,pc,?_,err,ledger⟩
  rw [reload,tag,addr.1,addr.2,low,high]
  rfl

#print axioms loadsError
#print axioms observed
end NiuePay.A64.Deferred.Capture.Projection.Lifetime.Failure
