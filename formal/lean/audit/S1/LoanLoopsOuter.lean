import LoanLoopsInner

/-! The inferred scalar rules establish the declared rank at the
header and at the tested guard. Every path back to this loop,
including an outer continue, reaches a smaller rank. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck
open Control Steps Contracts
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

open Lengths.SourceValues (Octet)

theorem checked {size : Nat} {fragment : Code}
    (fragment_ok : Preserves size fragment) (rules : Rules) {n : Nat} (fit : n ≤ 255)
    (p : Steps.Input) :
    condition (extent size) (sequence fragment) (Structured.returns (contract n p.write.value))
      (argument n p.value) := by
  have hn : Octet (n : Int) := ⟨Int.natCast_nonneg _,by omega⟩
  have first := rules.start p hn
  refine ⟨p.a,p.b,p.c,p.d,⟨rfl,rfl⟩,.num .u8 n,rfl,⟨.Int .U8,rfl,rfl,hn⟩,
    ⟨by decide,.Int .U8,rfl,rfl,hn⟩,⟨by decide,.Int .U16,rfl,rfl,first.total⟩,?_⟩
  have observe {k y : Int} {t : Frame} (h : Header n k y)
      (r : Ready n k y p.write t) : Seen 4 k.toNat t := by
    unfold Seen
    rw [Int.toNat_of_nonneg h.left.1]
    exact (Contracts.invariants h r).1
  refine ⟨AtHead n p,⟨(n : Int).toNat,n,0,rfl,first,rfl,rfl,rfl,rfl⟩,?_,?_⟩
  · rintro _ _ ⟨_,_,rfl,h,r⟩
    exact observe h r
  rintro _ s ⟨k,i,rfl,h,arg,arr,left,total⟩
  refine ⟨k,left,⟨.Int .U8,rfl,rfl,h.left⟩,⟨by decide,.Bool,rfl,rfl⟩,
    decide (k > 0),⟨rfl,rfl⟩,observe h ⟨arg,arr,left,total⟩,?_⟩
  split
  next took =>
    have pass := rules.turn p p.write h took
    have room : i < 65535 := by have := pass.after.add.2; omega
    refine ⟨k,left,⟨.Int .U8,rfl,rfl,h.left⟩,pass.pre,h.left.2,
      ⟨by decide,.Int .U8,rfl,rfl,pass.after.output⟩,p.write.a,p.write.b,p.write.c,p.write.d,
      ⟨rfl,arr⟩,.num .u8 (k-1),rfl,⟨.Int .U8,rfl,rfl,pass.after.output⟩,
      ⟨by decide,.Int .U8,rfl,rfl,pass.after.output⟩,i,total,⟨.Int .U16,rfl,rfl,h.total⟩,
      h.total.1,room,⟨by decide,.Int .U16,rfl,rfl,pass.after.add⟩,
      .num .u16 (i+1),rfl,⟨.Int .U16,rfl,rfl,pass.after.add⟩,
      ⟨by decide,.Int .U16,rfl,rfl,pass.after.add⟩,?_⟩
    simp only [actions,Control.chain,condition]
    apply fragment_ok (r := p.write) pass
    · exact ⟨arg,rfl,rfl,rfl⟩
    all_goals
      intro _ down state
      have exact_step : k.toNat - 1 = (k-1).toNat := by omega
      exact ⟨⟨by simp [back],fun _ => exact_step.symm ▸ observe down.1 state,rfl⟩,
        restart (p := p) down state⟩
  next stopped =>
    have result := rules.stop p p.write h (Bool.eq_false_iff.mpr stopped)
    have zero : k = 0 := by
      have lo := h.left.1
      have := h.inv
      omega
    subst k i
    refine ⟨rfl,rfl,?_⟩
    exact ⟨p.write.a,p.write.b,p.write.c,p.write.d,⟨rfl,arr⟩,.num .u16 n,total,rfl,
      ⟨rfl,h.total⟩,rfl,rfl,arg,left,total,rfl⟩

theorem typed {size : Nat} (f : Fragment) (space : width f ≤ size)
    (rules : Rules) {n : Nat} (fit : n ≤ 255) (r : Steps.Input) :
    condition (extent size) (counter f) (Structured.returns (contract n r.write.value))
      (argument n r.value) := by
  rw [loop_normalized]
  exact checked (family f (Nat.le_refl 7) (by omega)) rules fit r

#print axioms checked
#print axioms typed
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck
