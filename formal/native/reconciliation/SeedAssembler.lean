import SeedMachine

/-!
Reassemble the operand forms of the measured receipt loop. These are
word encodings for the fixed, in-range operands used by this image.
They do not check operands for arbitrary assembly programs. All ADRP
sites share a source page, and each conditional jump uses a signed
19-bit displacement relative to its own word index.
-/
namespace NiuePay.A64.Deferred.Capture.Generator

private def regs (d n : Nat) := d + (n <<< 5)

private def wideBit (wide : Bool) := if wide then 0x80000000 else 0

-- ORR Xd, XZR, #mask. Rotate a two-bit run in each nibble or a
-- single bit in each pair. These are the only five masks in the loop.
private def logical (rotation imms : Nat) :=
  0xb2000000 + (rotation <<< 16) + (imms <<< 10) + (31 <<< 5)

private def maskBase : Mask → Nat
  | .cc => logical 2 0x39
  | .threes => logical 0 0x39
  | .nines => logical 1 0x39
  | .aa => logical 1 0x3c
  | .fives => logical 0 0x3c

private def pageBase : Nat :=
  let pages := (0x10004a000 - 0x100003000) / 4096
  0x90000000 + ((pages % 4) <<< 29) + ((pages / 4) <<< 5)

private def quadPair (opcode d e off : Nat) :=
  opcode + ((off / 16) <<< 15) + (e <<< 10) + regs d 31

def Op.encode : Op → Nat
  | .mov d n => 0xaa000000 + (n <<< 16) + regs d 31
  | .zero wide d imm => 0x52800000 + wideBit wide + (imm <<< 5) + d
  | .keep wide d imm k => 0x72800000 + wideBit wide + ((k / 16) <<< 21) + (imm <<< 5) + d
  | .mask d m => maskBase m + d
  | .addI d n imm => 0x91000000 + (imm <<< 10) + regs d n
  | .page d => pageBase + d
  | .loadQ d n off => 0x3dc00000 + ((off / 16) <<< 10) + regs d n
  | .splat9 d => 0x4f00e400 + (9 <<< 5) + d
  | .save d n off => 0xf9000000 + ((off / 8) <<< 10) + regs d n
  | .restore d off => 0xf9400000 + ((off / 8) <<< 10) + regs d 31
  | .savePair d e off => quadPair 0xad000000 d e off
  | .restorePair d e off => quadPair 0xad400000 d e off
  | .indexed d n m => 0xf8607800 + (m <<< 16) + regs d n
  | .eor right d n m k =>
    0xca000000 + (if right then 0x400000 else 0) + (m <<< 16) + (k <<< 10) + regs d n
  | .mul d n m => 0x9b007c00 + (m <<< 16) + regs d n
  | .umulh d n m => 0x9bc07c00 + (m <<< 16) + regs d n
  | .shift right d n k =>
    let immr := if right then k else (64-k) % 64
    let imms := if right then 63 else 63-k
    0xd3400000 + (immr <<< 16) + (imms <<< 10) + regs d n
  | .add d n m k => 0x8b000000 + (m <<< 16) + (k <<< 10) + regs d n
  | .sub d n m => 0xcb000000 + (m <<< 16) + regs d n
  | .cmp n m => 0xeb000000 + (m <<< 16) + regs 31 n
  | .selectZero d m => 0x9a800000 + (m <<< 16) + (9 <<< 12) + regs d 31
  | .ror d n k => 0x93c00000 + (n <<< 16) + (k <<< 10) + regs d n
  | .udiv d n m => 0x9ac00800 + (m <<< 16) + regs d n
  | .msub d n m a => 0x9b008000 + (m <<< 16) + (a <<< 10) + regs d n

-- STUR uses signed, unscaled offsets from x10 at receipt byte 122.
private def store (opcode d disp : Nat) :=
  opcode + (((512 - disp) % 512) <<< 12) + regs d 10

def StoreOp.encode : StoreOp → Nat
  | .word d disp => store 0xf8000000 d disp
  | .quad d disp => store 0x3c800000 d disp
  | .byte d disp => store 0x38000000 d disp

private def displacement (bits pc target : Nat) :=
  (target + 2^bits - pc) % (2^bits)

/-- Both PC and target are word indices relative to 0x1000037a0. -/
def Branch.encode (pc : Nat) : Branch → Nat
  | .jump target => 0x14000000 + displacement 26 pc target
  | .hi target => 0x54000008 + (displacement 19 pc target <<< 5)
  | .zero reg target => 0xb4000000 + (displacement 19 pc target <<< 5) + reg
  | .done target => 0x54000000 + (displacement 19 pc target <<< 5)

theorem samples :
    [Op.encode (.mask 11 .cc), Op.encode (.page 13), Op.encode (.loadQ 0 13 1760),
     Op.encode (.keep false 2 15 16), Op.encode (.eor true 3 3 3 12),
     Op.encode (.shift false 7 7 1), Op.encode (.ror 4 4 1), Op.encode (.msub 7 5 6 4),
     StoreOp.encode (.word 20 122), StoreOp.encode (.quad 2 98), StoreOp.encode (.byte 19 1),
     Branch.encode 36 (.jump 90), Branch.encode 89 (.done 133), Branch.encode 96 (.hi 37),
     Branch.encode 116 (.hi 124), Branch.encode 117 (.zero 6 1127), Branch.encode 132 (.jump 65)] =
    [0xb202e7eb, 0xf000022d, 0x3dc1b9a0, 0x72a001e2, 0xca433063,
     0xd37ff8e7, 0x93c40484, 0x9b0690a7, 0xf8186154, 0x3c99e142, 0x381ff153,
     0x14000036, 0x54000580, 0x54fff8a8, 0x54000108, 0xb4007e46, 0x17ffffbd] := by decide

#print axioms samples
end NiuePay.A64.Deferred.Capture.Generator
