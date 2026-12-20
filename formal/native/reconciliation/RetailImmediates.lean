import RetailDecode

/-! Regression at 0x100177100 after the first batch. MOV from WZR uses
ORR immediate. Its bit 29 is set, as in TST, but it preserves flags.
All six such words in the measured caller are checked for arbitrary
incoming registers, not only for one checkpoint. -/
namespace NiuePay.RetailImmediates
open RetailDecode
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem moves (r : Registers) :
    scalar r 0x321f3fe3 = some [(3,0x1fffe)] ∧
    scalar r 0x321f3fe2 = some [(2,0x1fffe)] ∧
    scalar r 0x321e3fe3 = some [(3,0x3fffc)] ∧
    scalar r 0x321e3fe2 = some [(2,0x3fffc)] ∧
    scalar r 0x321d3fe3 = some [(3,0x7fff8)] ∧
    scalar r 0x321d3fe2 = some [(2,0x7fff8)] :=
  by
    change scalar (fun _ => 0) 0x321f3fe3 = _ ∧ scalar (fun _ => 0) 0x321f3fe2 = _ ∧
      scalar (fun _ => 0) 0x321e3fe3 = _ ∧ scalar (fun _ => 0) 0x321e3fe2 = _ ∧
      scalar (fun _ => 0) 0x321d3fe3 = _ ∧ scalar (fun _ => 0) 0x321d3fe2 = _
    decide +kernel

theorem preserve (r : Registers) (mem : Memory) :
    execute r mem 0x100177100 0x321f3fe3 =
      some ⟨0x100177104,[(3,131070)],none⟩ ∧
    updated [(3,131070)] r 32 = r 32 := by
  refine ⟨?_,rfl⟩
  change (scalar r 0x321f3fe3).bind (fun writes =>
    some (Effect.mk 0x100177104 writes none)) = _
  rw [(moves r).1]
  rfl

theorem testByte (r : Registers) :
    scalar r 0x72001c3f = some [(32,nz 32 (r 1 &&& 255))] := rfl

#print axioms moves
#print axioms preserve
#print axioms testByte
end NiuePay.RetailImmediates
