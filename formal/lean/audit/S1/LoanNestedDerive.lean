import LoanNestedJoin

/-! Derive typed conditions from the original statement types and
the rule for an arbitrary fragment. Arithmetic facts below come
from the indicated source obligations. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Steps
open Fixture (Row)
open Sequence.Certificates.NestedReceipt
open Lengths.SourceValues (Octet)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem derive {prog : Schema.Program} {id limit : Nat} {fragment : Code}
    (declared : layout prog id = some fields) (decoded : decode prog id limit = some (sequence fragment))
    (fragment_ok : Join fragment) (accepted : suffix) {n : Nat} (fit : n ≤ 255) (p : Input) :
    Valid prog id limit (input n p.a p.b p.c p.d) (contract n p.write.value) := by
  refine ⟨fields,sequence fragment,declared,decoded,?_⟩
  rintro _ rfl
  have hn : Octet (n : Int) := ⟨Int.natCast_nonneg _,by omega⟩
  have first := entry accepted.1 p hn
  refine ⟨p.a,p.b,p.c,p.d,⟨rfl,rfl⟩,.num .u8 n,rfl,⟨.Int .U8,rfl,rfl,hn⟩,
    ⟨by decide,.Int .U8,rfl,rfl,hn⟩,⟨by decide,.Int .U16,rfl,rfl,first.total⟩,?_⟩
  refine ⟨AtHead n p,⟨(n : Int).toNat,n,0,rfl,first,rfl,rfl,rfl,rfl⟩,?_⟩
  rintro _ s ⟨k,i,rfl,h,arg,arr,left,total⟩
  refine ⟨k,left,⟨.Int .U8,rfl,rfl,h.left⟩,⟨by decide,.Bool,rfl,rfl⟩,
    decide (k > 0),⟨rfl,rfl⟩,?_⟩
  split
  next took =>
    have pass := iteration accepted p p.write h took
    have room : i < 65535 := by have := pass.after.add.2; omega
    refine ⟨k,left,⟨.Int .U8,rfl,rfl,h.left⟩,pass.pre,h.left.2,
      ⟨by decide,.Int .U8,rfl,rfl,pass.after.output⟩,p.write.a,p.write.b,p.write.c,p.write.d,
      ⟨rfl,arr⟩,.num .u8 (k-1),rfl,⟨.Int .U8,rfl,rfl,pass.after.output⟩,
      ⟨by decide,.Int .U8,rfl,rfl,pass.after.output⟩,i,total,⟨.Int .U16,rfl,rfl,h.total⟩,
      h.total.1,room,⟨by decide,.Int .U16,rfl,rfl,pass.after.add⟩,
      .num .u16 (i+1),rfl,⟨.Int .U16,rfl,rfl,pass.after.add⟩,
      ⟨by decide,.Int .U16,rfl,rfl,pass.after.add⟩,?_⟩
    simp only [actions,Control.chain,vc]
    apply fragment_ok (r := p.write) pass
    · exact ⟨arg,rfl,rfl,rfl⟩
    · exact fun _ down state => restart (p := p) down state
    · exact fun _ down state => restart (p := p) down state
  next stopped =>
    have claim := accepted.2.2.2.2.2.2.2.2.1
    have result := returns claim p p.write h (Bool.eq_false_iff.mpr stopped)
    have zero : k = 0 := by
      have lo := h.left.1
      have := h.inv
      omega
    subst k i
    exact ⟨p.write.a,p.write.b,p.write.c,p.write.d,⟨rfl,arr⟩,.num .u16 n,total,rfl,
      ⟨rfl,h.total⟩,rfl,rfl,arg,left,total,rfl⟩

theorem from_goals (accepted : suffix) {n : Nat} (fit : n ≤ 255) (x y u v : Row)
    (o : Nat → Choice) :
    Good program 9 13 (argument n (rows x y u v)) (contract n (written x y u v)) o :=
  arbitrary_body linked_services
    (derive (fragment := inner) declared parsed nested accepted fit ⟨x,y,u,v⟩) rfl o

#print axioms derive
#print axioms from_goals
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Steps
