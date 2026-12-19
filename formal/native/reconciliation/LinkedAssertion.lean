import LinkedService

/-!
Read the comparison and assertion path of the measured closure. Each
return stores two (u64,u8) pairs in distinct frame slots. Only the nine
field bytes of each pair are initialized, leaving seven bytes of padding.
The linked assertion handler is an entry point, not a nonreturning axiom.
-/
namespace NiuePay.A64.Residual.Assertion
open NiuePay.Batch Bytes Driver CallerInput.A64
open CallerInput.A64.AdaptiveCaller (first panic)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

structure Plan where
  count : Nat
  status : Nat
  required : Nat
  zero : Nat
  expected : Word
  countFail : Nat
  statusFail : Nat
  deriving DecidableEq

-- STUR X or STURB W with a negative, unscaled imm9 and X29 base.
private def displacement (w opcode src : Nat) : Option Nat := do
  let imm := w / 4096 % 512
  guard (w = opcode + 4096 * imm + 32 * 29 + src ∧ 256 ≤ imm)
  return 512 - imm

-- Every B.NE in these blocks has a positive, word-scaled displacement.
private def bne (w pc : Nat) : Option Nat := do
  let imm := w / 32 % 524288
  guard (w = 0x54000001 + 32 * imm ∧ imm < 262144)
  return pc + imm

/-- Decode the caller's actual two stores, expected two stores and both
tests. The first two sites use a preserved W21 loaded before the call.
Subsequent sites load the width into W8 after the two actual stores. -/
def decode (words : List Nat) (i : Nat) : Option Plan := do
  let site ← Mach.sites[i]?
  let count ← displacement (← words[site+1]?) 0xf8000000 0
  let status ← displacement (← words[site+2]?) 0x38000000 1
  let counter := if i < 2 then 21 else 8
  let mov ← words[if i < 2 then site-5 else site+3]?
  let imm := mov / 32 % 65536
  guard (mov = 0x52800000 + 32 * imm + counter)
  let pc := if i < 2 then site+3 else site+4
  let required ← displacement (← words[pc]?) 0xf8000000 counter
  let clear ← displacement (← words[pc+1]?) 0x38000000 31
  guard ((← words[pc+2]?) = 0xeb00001f + 65536 * counter)
  let countFail ← bne (← words[pc+3]?) (pc+3)
  guard ((← words[pc+4]?) = 0x72001c3f)
  let statusFail ← bne (← words[pc+5]?) (pc+5)
  return ⟨count,status,required,clear,BitVec.ofNat 64 imm,countFail,statusFail⟩

def width (i : Nat) := blockEnd i - blockStart i

def checked (i : Nat) : Plan := ⟨64,56,48,40,width i,278,278⟩

theorem sites :
    (ClosureCalls.decode Mach.closureWords first panic).map
      (List.map ClosureCalls.Call.site) = some Mach.sites := by rfl

theorem decoded (i : Nat) (hi : i < 16) :
    decode Mach.closureWords i = some (checked i) := by
  have all : (List.range 16).all (fun k =>
      decide (decode Mach.closureWords k = some (checked k))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all i (List.mem_range.mpr hi))

private def sub (w dst : Nat) : Option Word := do
  let imm := w / 1024 % 4096
  guard (w = 0xd1000000 + 1024 * imm + 32 * 29 + dst)
  return BitVec.ofNat 64 imm

structure Entry where
  x0 : Word
  x1 : Word
  pc : Word
  lr : Word

def target (words : List Nat) (fp slide : Word) (pc : Nat) : Option Entry := do
  let a ← sub (← words[pc]?) 0
  let b ← sub (← words[pc+1]?) 1
  let (dest, link) ← ClosureCalls.jump words first slide (pc+2)
  return ⟨fp-a, fp-b, dest, link⟩

def entry (base slide : Word) : Entry :=
  ⟨base+96, base+112, slide+panic, slide+ClosureCalls.address first 281⟩

theorem branch (base slide : Word) :
    target Mach.closureWords (base+160) slide 278 = some (entry base slide) := by
  have edge := (ClosureCalls.linked Fetch.endpoints.2.2.2.2.2.2.2 slide).1
  change (do
    let (dest, link) ← ClosureCalls.jump Mach.closureWords first slide 280
    return (⟨base+160-64, base+160-48, dest, link⟩ : Entry)) = _
  rw [edge]
  simp only [Option.bind_eq_bind, Option.bind_some, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem mapped :
    Mach.mapping Mach.image Mach.length = true ∧ Mach.symbols Mach.image = true ∧
    Mach.starts Mach.image = true ∧ panic.toNat = Mach.base + Mach.panic ∧
    0x838 ≤ Mach.panic ∧ Mach.panic + 36 ≤ 0x838 + 0x49920 ∧
    Mach.u32 Mach.image Mach.panic = 0xd10083ff :=
  ⟨Mach.mapped, Mach.names, Mach.boundaries, rfl, by decide, by decide, rfl⟩

#print axioms sites
#print axioms decoded
#print axioms branch
#print axioms mapped
end NiuePay.A64.Residual.Assertion
