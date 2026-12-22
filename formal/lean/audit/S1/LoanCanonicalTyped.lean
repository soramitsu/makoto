import LoanCanonicalJoin

/-! These are the three scalar proof rules required at the loop. They
can be derived from different inventories. The theorem for any decoded
body is independent of the number of temporary flags and their values. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical
open Control Steps
open Sequence.Certificates.NestedReceipt
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

open Lengths.SourceValues (Octet)

structure Rules : Prop where
  start : ∀ (_p : Steps.Input) {x : Int}, Octet x → Header x x 0
  turn : ∀ (_p _r : Steps.Input) {x k y : Int}, Header x k y →
    decide (k > 0) = true → Pass x k y
  stop : ∀ (_p _r : Steps.Input) {x k y : Int}, Header x k y →
    decide (k > 0) = false → y = x

theorem previous (g : suffix) : Rules :=
  ⟨fun p _ h => entry g.1 p h,
   fun p r _ _ _ h taken => iteration g p r h taken,
   fun p r _ _ _ h done => Steps.returns g.2.2.2.2.2.2.2.2.1 p r h done⟩

theorem checked {size : Nat} {fragment : Code}
    (fragment_ok : Preserves size fragment) (rules : Rules) {n : Nat} (fit : n ≤ 255)
    (p : Steps.Input) :
    vc (extent size) (sequence fragment) (Structured.returns (contract n p.write.value))
      (argument n p.value) := by
  have hn : Octet (n : Int) := ⟨Int.natCast_nonneg _,by omega⟩
  have first := rules.start p hn
  refine ⟨p.a,p.b,p.c,p.d,⟨rfl,rfl⟩,.num .u8 n,rfl,⟨.Int .U8,rfl,rfl,hn⟩,
    ⟨by decide,.Int .U8,rfl,rfl,hn⟩,⟨by decide,.Int .U16,rfl,rfl,first.total⟩,?_⟩
  refine ⟨AtHead n p,⟨(n : Int).toNat,n,0,rfl,first,rfl,rfl,rfl,rfl⟩,?_⟩
  rintro _ s ⟨k,i,rfl,h,arg,arr,left,total⟩
  refine ⟨k,left,⟨.Int .U8,rfl,rfl,h.left⟩,⟨by decide,.Bool,rfl,rfl⟩,
    decide (k > 0),⟨rfl,rfl⟩,?_⟩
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
    simp only [actions,Control.chain,vc]
    apply fragment_ok (r := p.write) pass
    · exact ⟨arg,rfl,rfl,rfl⟩
    · exact fun _ down state => restart (p := p) down state
    · exact fun _ down state => restart (p := p) down state
  next stopped =>
    have result := rules.stop p p.write h (Bool.eq_false_iff.mpr stopped)
    have zero : k = 0 := by
      have lo := h.left.1
      have := h.inv
      omega
    subst k i
    exact ⟨p.write.a,p.write.b,p.write.c,p.write.d,⟨rfl,arr⟩,.num .u16 n,total,rfl,
      ⟨rfl,h.total⟩,rfl,rfl,arg,left,total,rfl⟩

theorem typed {size : Nat} (f : Fragment) (space : width f ≤ size)
    (rules : Rules) {n : Nat} (fit : n ≤ 255) (r : Steps.Input) :
    vc (extent size) (counter f) (Structured.returns (contract n r.write.value))
      (argument n r.value) := by
  rw [normalized]
  exact checked (family f (Nat.le_refl 7) (by omega)) rules fit r

theorem valid {p : Schema.Program} {id fuel size : Nat} {f : Fragment}
    (slots : layout p id = some (extent size)) (space : width f ≤ size)
    (code : decode p id fuel = some (counter f)) (rules : Rules)
    {n : Nat} (fit : n ≤ 255) (r : Steps.Input) :
    Valid p id fuel (input n r.a r.b r.c r.d) (contract n r.write.value) := by
  refine ⟨_,_,slots,code,?_⟩
  rintro _ rfl
  exact typed f space rules fit r

theorem substitution {raw : Windows.CoreBytes.Bytes} {p : Schema.Program}
    {id fuel size : Nat} {f : Fragment}
    (read : Windows.CoreBytes.Projected raw Schema.decode p) (link : Interface p)
    (slots : layout p id = some (extent size)) (space : width f ≤ size)
    (code : decode p id fuel = some (counter f)) (rules : Rules)
    {n : Nat} (fit : n ≤ 255) (r : Steps.Input) (o : Nat → Choice) :
    ∀ q, Windows.CoreBytes.Projected raw Schema.decode q →
      Good q id fuel (argument n r.value) (contract n r.write.value) o :=
  fun q data => from_bytes read link (valid slots space code rules fit r) q data _ rfl o

#print axioms checked
#print axioms typed
#print axioms substitution
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical
