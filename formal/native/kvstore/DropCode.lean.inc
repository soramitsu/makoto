import audit.NativeProof.AxiomCheck

/-!
Decoder for two contiguous history destructors. The PC and link register
are in instruction slots relative to the box entry. Control transfers
outside these routines must go to the verified libSystem free stub.
Only the register combinations used in this image are supported.
-/
namespace NativeProof.DropCode

abbrev Word := BitVec 32

inductive Op where
  | pushPair | saveLink | setFrame | restoreLink | popPair
  | keepArg | passSaved | ret
  | zeroArg (target : Nat)
  | zeroTmp (target : Nat)
  | zeroByte (target : Nat)
  | zeroSaved (target : Nat)
  | loadCap (offset : Nat)
  | loadTag (offset : Nat)
  | loadSaved (offset : Nat)
  | loadPtr (offset : Nat)
  | loadFirst (offset : Nat)
  | call (target : Nat)
  | jump (target : Nat)
  deriving Repr, DecidableEq

def relative (pc : Nat) (delta : Int) : Option Nat :=
  if pc + delta < 0 then none else some (pc + delta).toNat

def decode (pc : Nat) (w : Word) : Option Op := do
  -- Both pair instructions and their pre/post index modes are pinned.
  if w = 0xa9be4ff4 then return .pushPair     -- STP X20,X19,[SP,#-32]!
  if w = 0xa9017bfd then return .saveLink     -- STP X29,X30,[SP,#16]
  if w = 0x910043fd then return .setFrame     -- ADD X29,SP,#16
  if w = 0xa9417bfd then return .restoreLink  -- LDP X29,X30,[SP,#16]
  if w = 0xa8c24ff4 then return .popPair      -- LDP X20,X19,[SP],#32
  if w = 0xaa0003f3 then return .keepArg      -- MOV X19,X0
  if w = 0xaa1303e0 then return .passSaved    -- MOV X0,X19
  if w = 0xd65f03c0 then return .ret          -- RET X30
  if w >>> 26 = 0x25 then return .call (← relative pc (w.truncate 26).toInt)
  if w >>> 26 = 0x05 then return .jump (← relative pc (w.truncate 26).toInt)
  let test := w &&& 0xff00001f
  let dest := relative pc ((w >>> 5).truncate 19).toInt
  if test = 0xb4000000 then return .zeroArg (← dest)
  if test = 0xb4000008 then return .zeroTmp (← dest)
  if test = 0x34000008 then return .zeroByte (← dest)
  if test = 0xb4000013 then return .zeroSaved (← dest)
  let load := w &&& 0xffc003ff
  let imm := ((w >>> 10) &&& 4095).toNat
  if load = 0xf9400008 then return .loadFirst (imm * 8) -- X8 from X0
  if load = 0x39400268 then return .loadTag imm         -- W8 from X19
  if load = 0xf9400268 then return .loadCap (imm * 8)   -- X8 from X19
  if load = 0xf9400260 then return .loadPtr (imm * 8)   -- X0 from X19
  if load = 0xf9400273 then return .loadSaved (imm * 8) -- X19 from X19
  none

def translate (words : List Word) := words.zipIdx.mapM fun (w, pc) => decode pc w

def body : List Op := [
  .zeroArg 10, .pushPair, .saveLink, .setFrame, .keepArg, .call 11,
  .passSaved, .restoreLink, .popPair, .jump 58, .ret,
  .pushPair, .saveLink, .setFrame, .keepArg, .loadFirst 16,
  .zeroTmp 19, .loadPtr 0, .call 58,
  .loadTag 24, .zeroByte 25, .loadCap 48, .zeroTmp 25, .loadPtr 32, .call 58,
  .loadSaved 56, .zeroSaved 33, .passSaved, .call 11,
  .passSaved, .restoreLink, .popPair, .jump 58,
  .restoreLink, .popPair, .ret]

-- Resolve ADRP X16, LDR X16,[X16,#imm], BR X16 independently of
-- disassembly text. The loader supplies the external binding at this slot.
def stubSlot (pc : Nat) (words : List Word) : Option Nat := do
  let [a, b, c] := words | none
  guard (a &&& 0x9f00001f = 0x90000010)
  guard (b &&& 0xffc003ff = 0xf9400210)
  guard (c = 0xd61f0200)
  let imm := (((a >>> 5) &&& 0x7ffff) <<< 2) ||| ((a >>> 29) &&& 3)
  let page ← relative (pc / 4096) (imm.truncate 21).toInt
  let slot := page * 4096 + ((b >>> 10) &&& 4095).toNat * 8
  guard (slot + 8 ≤ 2 ^ 64)
  return slot

structure Image where
  box : Nat
  node : Nat
  stub : Nat
  binding : Nat
  code : List Word
  veneer : List Word

def decodeImage (im : Image) : Option (List Op) := do
  guard (im.box % 4 = 0 ∧ im.node = im.box + 44 ∧ im.stub = im.box + 58 * 4)
  guard (im.stub + 12 ≤ 2 ^ 64 ∧ stubSlot im.stub im.veneer = some im.binding)
  guard (im.code.length = 36)
  translate im.code

end NativeProof.DropCode
