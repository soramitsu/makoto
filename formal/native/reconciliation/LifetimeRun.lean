import LifetimeTail
import LifetimeExternal

/-!
Connect the seven returning calls to the two possible exits. The
trace is obtained from X0 at each transfer. Compare it against all
eight original capacities and discharge one token per allocation.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Lifetime
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 12288
set_option maxHeartbeats 1600000
set_option format.width 200

attribute [local irreducible] walk finish

def run (slide : Word) (f : Primitive) (x : Regs) (m : Memory) :
    Option (Return × List Word) := do
  let (u,ps) ← walk slide f x m 7
  let (z,qs) ← finish slide f u
  return (z,ps ++ qs)

variable {x : Regs} {m : Memory} {v : Vectors} {b : Bases} {f : Primitive} {slide : Word}

theorem executed (h : Input x m v b) (free : External f (x 31) (owned v b))
    (aligned : slide.toNat % 4096 = 0) :
    ∃ z, run slide f x m = some (z,owned v b) ∧ Returned x m z := by
  obtain ⟨u,ran,inv⟩ := walked h free aligned (Nat.le_refl 7)
  obtain ⟨z,done,post⟩ := finished h inv free aligned
  refine ⟨z,?_,post⟩
  have last : owned v b = owners v b (List.range 7) ++ owners v b [7] := by
    unfold owned owners
    rw [show List.range 8 = List.range 7 ++ [7] from List.range_succ,
        List.filter_append,List.map_append]
  rw [run,ran,last]
  simp only [Option.bind_eq_bind,Option.bind_some,done]
  rfl

theorem exactTrace (h : Input x m v b) (free : External f (x 31) (owned v b))
    (aligned : slide.toNat % 4096 = 0) {z : Return} {ps : List Word}
    (done : run slide f x m = some (z,ps)) :
    Returned x m z ∧ ps.Nodup ∧ consume (owned v b) ps = some [] ∧
      (∀ p, p ∈ ps ↔ ∃ i, i < 8 ∧ (v i).cap ≠ 0 ∧ b i = p) := by
  obtain ⟨r,ran,out⟩ := executed h free aligned
  cases Option.some.inj (ran.symm.trans done)
  exact ⟨out,unique h.space,(exhausted _ _).mpr rfl,fun _ => owner _⟩

theorem stressed (h : Input x m v b)
    (nonnull : ∀ i, i < 8 → (v i).cap ≠ 0 → b i ≠ 0)
    (aligned : slide.toNat % 4096 = 0) :
    ∃ z, run slide (clobber (x 31)) x m = some (z,owned v b) ∧ Returned x m z :=
  executed h (adversary _ nonnull) aligned

#print axioms executed
#print axioms exactTrace
#print axioms stressed
end NiuePay.A64.Deferred.Capture.Projection.Lifetime
