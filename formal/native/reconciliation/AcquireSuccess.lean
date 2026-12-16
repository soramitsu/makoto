import AcquireReturn

/-!
Successful return exposes a complete opening condition for the
bounded caller. At length zero no allocator hypothesis is needed.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Acquire
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 12288
set_option maxHeartbeats 1800000
set_option format.width 200

def count (x : Regs) : Nat := if requested x = 0 then 0 else 8

variable {x : Regs} {b : Bases} {effect : Effects}

theorem noneNeeded (x : Regs) (b : Bases) (empty : requested x = 0) :
    Contract x (requested x) (count x) b := by
  rw [count,if_pos empty]
  constructor <;> intros <;> omega

theorem allReady (r : Room x) (pres : Preserves x effect)
    (h : Contract x (requested x) (count x) b) (slide : Word) (a : Memory) :
    ∃ m, scratch x slide a b effect = some (m,none) ∧
      Grid m (cells x) (requested x) (count x) b ∧ Frame x (base x slide a) m := by
  by_cases zero : requested x = 0
  · obtain ⟨z,init,live,held⟩ := begun r slide a 0 b
    rw [scratch,if_pos ((splitAt x).mpr zero),count,if_pos zero,zero]
    refine ⟨z,?_,live,held⟩
    simp only [init,Option.bind_eq_bind,Option.bind_some,emptyRead live]
    rfl
  · have all := successPrefix r pres (Nat.pos_of_ne_zero zero) (limit x) h.count h.prior slide a
    rw [count,if_neg zero] at all
    rw [scratch,if_neg (fun e => zero ((splitAt x).mp e)),count,if_neg zero]
    exact all

theorem ready (r : Room x) (pres : Preserves x effect)
    (h : Contract x (requested x) (count x) b) (slide : Word) (a : Memory)
    (f : Lifetime.Primitive) :
    ∃ z, reserve x slide a b effect f = some (z,[]) ∧ z.regs 31 = Bridge.Init.sp x ∧
      z.pc = slide + 0x100000d0c ∧ Bridge.Edges.reserve z.mem (z.regs 31) = some 25 ∧
      Bridge.Opening x a z.mem (vectors (requested x) (count x) b z.mem) (pointers b (count x)) := by
  obtain ⟨m,ran,live,held⟩ := allReady r pres h slide a
  have full : complete x (count x) := by
    unfold complete count
    split <;> omega
  obtain ⟨z,done,sp,pc,_,ok⟩ := accepted r held live full h ran f
  exact ⟨z,done,sp,pc,by rw [sp]; exact (Bridge.opened ok).2.2,ok⟩

theorem skipped (r : Room x) (empty : requested x = 0)
    (slide : Word) (a : Memory) (b : Bases) (e : Effects) (f : Lifetime.Primitive) :
    ∃ z, reserve x slide a b e f = some (z,[]) ∧
      Bridge.Edges.reserve z.mem (z.regs 31) = some 25 ∧
      Bridge.Opening x a z.mem (vectors 0 0 b z.mem) (pointers b 0) := by
  obtain ⟨m,start,live,held⟩ := begun r slide a 0 b
  have ran : scratch x slide a b e = some (m,none) := by
    rw [scratch,if_pos ((splitAt x).mpr empty)]
    simp only [start,Option.bind_eq_bind,Option.bind_some,emptyRead live]
    rfl
  have h := noneNeeded x b empty
  rw [count,if_pos empty] at h
  have state : Grid m (cells x) (requested x) 0 b := by rw [empty]; exact live
  obtain ⟨z,done,sp,_,_,ok⟩ := accepted r held state (.inl empty) h ran f
  refine ⟨z,done,by rw [sp]; exact (Bridge.opened ok).2.2,?_⟩
  rw [empty] at ok
  exact ok

#print axioms noneNeeded
#print axioms allReady
#print axioms ready
#print axioms skipped
end NiuePay.A64.Deferred.Capture.Projection.Acquire
