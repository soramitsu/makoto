import BridgeProgram

/-!
The `Columns` destructor of the bounded Apple ARM64 relink. Reassemble
the function, decode the two header loads and conditional skip at each
column, and resolve all transfers. The eighth field restores the
frame before either a tail branch or a direct return. The stub loads
the lazy pointer checked by the Mach-O reader. The dynamic resolver
and the implementation of free are external.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Lifetime.Image
open NiuePay.Batch ColumnMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option format.width 200

def base : Nat := 0x10000180c
def stub : Nat := 0x10003e4ec
def slot : Nat := 0x100054100
def pc (i : Nat) : Word := BitVec.ofNat 64 (base + 4*i)

def words : List Nat := [
  0xa9be4ff4,0xa9017bfd,0x910043fd,0xaa0003f3,
  0xf9400008,0xb4000068,0xf9400660,0x9400f331,
  0xf9400e68,0xb4000068,0xf9401260,0x9400f32d,
  0xf9401a68,0xb4000068,0xf9401e60,0x9400f329,
  0xf9402668,0xb4000068,0xf9402a60,0x9400f325,
  0xf9403268,0xb4000068,0xf9403660,0x9400f321,
  0xf9403e68,0xb4000068,0xf9404260,0x9400f31d,
  0xf9404a68,0xb4000068,0xf9404e60,0x9400f319,
  0xf9405668,0xb40000a8,0xf9405a60,0xa9417bfd,0xa8c24ff4,0x1400f313,
  0xa9417bfd,0xa8c24ff4,0xd65f03c0]

def stubWords : List Nat := [0xd00000b0,0xf9408210,0xd61f0200]

private def pair (op a b imm : Nat) := op + imm*32768 + b*1024 + 31*32 + a
private def load (d r n : Nat) := 0xf9400000 + n/8*1024 + r*32 + d
private def jump (op i : Nat) := op + (stub - (base + 4*i))/4

def setup := [pair 0xa9800000 20 19 (128-32/8),pair 0xa9000000 29 30 (16/8),
              0x91000000 + 16*1024 + 31*32 + 29,0xaa0003e0 + 19]
def restore := [pair 0xa9400000 29 30 (16/8),pair 0xa8c00000 20 19 (32/8)]

private def field (c : Nat) :=
  [load 8 (if c = 0 then 0 else 19) (24*c),
   0xb4000000 + (if c = 7 then 5 else 3)*32 + 8,
   load 0 19 (24*c+8)] ++
  if c = 7 then restore ++ [jump 0x14000000 37] else [jump 0x94000000 (7+4*c)]

def assemble := setup ++ (List.range 8).flatMap field ++ restore ++ [0xd65f03c0]

theorem matched : words = assemble ∧ words.length = 41 := by decide +kernel

theorem frames :
    words.take 4 = setup ∧ (words.drop 35).take 2 = restore ∧
    words.drop 38 = restore ++ [0xd65f03c0] := by decide +kernel

def dispatch (slide : Word) :=
  Boundary.Image.caller[219]?.bind fun w => AdapterCall.bl w (slide + Bridge.Edges.pc 219)

theorem linked (slide : Word) :
    dispatch slide = some (slide + 0x10000180c,slide + 0x100001028) :=
  Bridge.Edges.calls slide 219 .dropColumns (by simp [Bridge.Edges.sites])

structure Block where
  capacity : Nat
  pointer : Nat
  skip : Nat
  tail : Bool
  deriving DecidableEq

private def offsetOf (w d r : Nat) : Option Nat :=
  if w / 2^22 = 0xf9400000 / 2^22 ∧ w % 1024 = 32*r + d then
    some (w / 1024 % 4096 * 8)
  else none

/-- Decode positive CBZ displacements only. The first capacity comes
from X0. All later accesses use its saved copy in X19. -/
def decode (c : Nat) : Option Block := do
  if c ≥ 8 then none else
    let i := 4+4*c
    let cap ← offsetOf (← words[i]?) 8 (if c = 0 then 0 else 19)
    let test ← words[i+1]?
    if test / 2^23 ≠ 0xb4000000 / 2^23 ∨ test % 32 ≠ 8 then none else
      let ptr ← offsetOf (← words[i+2]?) 0 19
      let target := i+1 + test / 32 % 2^18
      let call ← words[i+3]?
      if call / 2^26 = 0x25 then some ⟨cap,ptr,target,false⟩
      else if (words.drop (i+3)).take 2 = restore ∧ (← words[i+5]?) / 2^26 = 5 then
        some ⟨cap,ptr,target,true⟩
      else none

theorem decoded {c : Nat} (hc : c < 8) :
    decode c = some ⟨24*c,24*c+8,if c = 7 then 38 else 8+4*c,decide (c = 7)⟩ := by
  have all : ∀ i : Fin 8, decode i.val =
      some ⟨24*i.val,24*i.val+8,if i.val = 7 then 38 else 8+4*i.val,decide (i.val = 7)⟩ :=
    by decide +kernel
  exact all ⟨c,hc⟩

def invoke (slide : Word) (c : Nat) :=
  let i := 7+4*c
  words[i]?.bind fun w => AdapterCall.bl w (slide + pc i)

theorem calls (slide : Word) {c : Nat} (hc : c < 7) :
    invoke slide c = some (slide + 0x10003e4ec,slide + pc (8+4*c)) := by
  have all : ∀ j : Fin 7,
      (words[7+4*j.val]?.bind fun w => AdapterCall.bl w (pc (7+4*j.val))) =
        some (0x10003e4ec,pc (8+4*j.val)) := by decide +kernel
  have unslid : (words[7+4*c]?.bind fun w => AdapterCall.bl w (pc (7+4*c))) =
      some (0x10003e4ec,pc (8+4*c)) := all ⟨c,hc⟩
  unfold invoke
  dsimp only
  cases h : words[7+4*c]? with
  | none => rw [h] at unslid; cases unslid
  | some w =>
    rw [h] at unslid
    exact AdapterCall.relocate (w := w) (pc := pc (7+4*c)) unslid slide

def branch (slide lr : Word) : Option (Word × Word) := do
  let w ← words[37]?
  if w / 2^26 = 5 then some (slide + pc 37 + (AdapterCall.signedImmediate w <<< 2),lr)
  else none

theorem tail (slide lr : Word) : branch slide lr = some (slide + 0x10003e4ec,lr) := by
  change some (slide + pc 37 + (AdapterCall.signedImmediate 0x1400f313 <<< 2),lr) = _
  rw [BitVec.add_assoc]
  rfl

/-- ADRP X16, LDR X16, BR X16. The address slide must preserve pages. -/
def stubAddress (slide : Word) : Option Word := do
  let a ← stubWords[0]?
  let b ← stubWords[1]?
  let t ← stubWords[2]?
  if a / 2^31 = 1 ∧ a / 2^24 % 32 = 16 ∧ a % 32 = 16 ∧ t = 0xd61f0200 then
    let pages := BitVec.ofNat 21 (a / 32 % 2^19 * 4 + a / 2^29 % 4)
    let here := slide + BitVec.ofNat 64 stub
    let page := here - BitVec.ofNat 64 (here.toNat % 4096)
    let off ← offsetOf b 16 16
    return page + (pages.signExtend 64 <<< 12) + BitVec.ofNat 64 off
  else none

theorem imported (slide : Word) (aligned : slide.toNat % 4096 = 0) :
    stubAddress slide = some (slide + 0x100054100) := by
  have low : (slide + (0x10003e4ec : Word)).toNat % 4096 = 0x4ec := by
    rw [BitVec.toNat_add,show (0x10003e4ec : Word).toNat = 0x10003e4ec by rfl]
    omega
  change some (slide + 0x10003e4ec -
    BitVec.ofNat 64 ((slide + (0x10003e4ec : Word)).toNat % 4096) + 0x16000 + 0x100) = _
  rw [low,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
  rfl

#print axioms matched
#print axioms frames
#print axioms linked
#print axioms decoded
#print axioms calls
#print axioms tail
#print axioms imported
end NiuePay.A64.Deferred.Capture.Projection.Lifetime.Image
