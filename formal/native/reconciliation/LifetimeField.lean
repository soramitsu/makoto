import LifetimeMemory
import LifetimeImage

/-!
Read capacities in the current memory. An empty allocation skips the
pointer load altogether. For a nonempty allocation pass the loaded
address even when the length is zero. Physical stack saves are already
live at the first test, and may be the only surviving copy of LR.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Lifetime
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 12288
set_option maxHeartbeats 1600000
set_option format.width 200

attribute [local irreducible] Image.decode ColumnMemory.read64

def inspect (c : Nat) (u : CPU) : Option (CPU × Bool) := do
  let block ← Image.decode c
  if block.tail = decide (c = 7) ∧ block.skip = (if c = 7 then 38 else 8+4*c) then
    let n ← read64 u.mem (offset (source c u.x) block.capacity)
    let y := Bridge.Exit.put u.x 8 n
    if n = 0 then return (⟨y,u.mem⟩,false)
    else
      let p ← read64 u.mem (offset (y 19) block.pointer)
      return (⟨Bridge.Exit.put y 0 p,u.mem⟩,true)
  else none

structure Field (u t : CPU) (v : Vectors) (b : Bases) (c : Nat) : Prop where
  regs : Bank u.x t.x
  mem : t.mem = u.mem
  ptr : (v c).cap ≠ 0 → t.x 0 = b c

variable {x : Regs} {m : Memory} {v : Vectors} {b : Bases} {c : Nat} {u t : CPU}

theorem checked (h : Input x m v b) (inv : Live x m c u) (hc : c < 8) :
    ∃ t, inspect c u = some (t,decide ((v c).cap ≠ 0)) ∧ Field u t v b c := by
  obtain ⟨cap,ptr⟩ := reads h inv hc
  have zero : (BitVec.ofNat 64 (v c).cap = 0) ↔ (v c).cap = 0 := by
    rw [← BitVec.toNat_inj,capacity h.space hc]
    rfl
  rw [inspect,Image.decoded hc]
  simp only [Option.bind_eq_bind,Option.bind_some,and_self,if_true,cap,zero]
  by_cases empty : (v c).cap = 0
  · simp only [empty,if_true,ne_eq,not_true_eq_false,decide_false]
    refine ⟨_,rfl,?_,rfl,fun ne => (ne empty).elim⟩
    intro i hi
    simp only [Bridge.Exit.put,beq_iff_eq,if_neg (show i ≠ 8 by omega)]
  · have data : (Bridge.Exit.put u.x 8 (BitVec.ofNat 64 (v c).cap)) 19 = u.x 19 := rfl
    simp only [if_neg empty,data,ptr,Option.bind_some,decide_eq_true empty]
    refine ⟨_,rfl,?_,rfl,fun _ => rfl⟩
    intro i hi
    simp only [Bridge.Exit.put,beq_iff_eq,if_neg (show i ≠ 0 by omega),if_neg (show i ≠ 8 by omega)]

theorem Field.skip (a : Field u t v b c) (live : Live x m c u) : Live x m (c+1) t := by
  refine ⟨(a.regs 19 (by decide)).trans live.head,by omega,
    (a.regs 31 (.inr rfl)).trans live.sp,?_,?_,?_⟩
  · intro i hi lo
    exact (a.regs i (by omega)).trans (live.bank i hi lo)
  · rw [a.mem]; exact live.kept
  · rw [a.mem]; exact live.saves

theorem Field.member (a : Field u t v b c) (hc : c < 8) (ne : (v c).cap ≠ 0) :
    t.x 0 ∈ owned v b := (owner _).mpr ⟨c,hc,ne,(a.ptr ne).symm⟩

def link (t : CPU) (lr : Word) : CPU := ⟨Bridge.Exit.put t.x 30 lr,t.mem⟩

theorem Field.linked (a : Field u t v b c) (lr : Word) :
    Bank u.x (link t lr).x ∧ (link t lr).mem = u.mem ∧
    (link t lr).x 30 = lr ∧ (link t lr).x 0 = t.x 0 := by
  refine ⟨?_,a.mem,rfl,rfl⟩
  intro i hi
  change Bridge.Exit.put t.x 30 lr i = _
  simp only [Bridge.Exit.put,beq_iff_eq,if_neg (show i ≠ 30 by omega)]
  exact a.regs i hi

#print axioms checked
#print axioms Field.skip
#print axioms Field.member
#print axioms Field.linked
end NiuePay.A64.Deferred.Capture.Projection.Lifetime
