/- Raw A64 decoding for the Windows console audit. Each instruction defines
   simultaneous effects on the incoming state. A reserved encoding, unsupported
   operand or unmodeled condition has no transition. -/
import Windows

namespace Windows.Arm64

private def field (w pos bits : Nat) := (w >>> pos) &&& (2^bits - 1)
private def flag (w pos : Nat) := field w pos 1 == 1
private def signed (n bits : Nat) :=
  if n < 2^(bits-1) then n else word + n - 2^bits

private def num (n : Nat) : Expr := .lit (.num n)
private def image (n : Nat) : Expr := .lit (.image (n % word))

-- Slot 31 holds SP. In an encoding that selects ZR the operand is a literal.
-- X18 belongs to Windows. The model cannot read or update the platform register.
private def read (bits r : Nat) : Option Expr := do
  guard (r != 18)
  if r == 31 then return num 0
  return if bits == 64 then .reg r else .low 32 (.reg r)

private def write (bits r : Nat) (v : Expr) : Option (List Effect) := do
  guard (r != 18 && r != 31)
  return [.set r (.low bits v)]

-- Z and C are the only PSTATE flags read by this fragment.
private def condition (cc : Nat) : Option Expr := do
  let z := Expr.reg 64
  let c := Expr.reg 65
  let test ← match cc >>> 1 with
    | 0 => some z
    | 1 => some c
    | 4 => some (.bin .band c (.bin .eq z (num 0)))
    | _ => none
  return if flag cc 0 then .bin .eq test (num 0) else test

private def branch (pc w bits rd rn : Nat) : Option (List Effect) := do
  let next := image (pc+4)
  if w == 0xd65f03c0 then return [.jump (.reg 30)] -- RET
  if w &&& 0xfffffc1f == 0xd61f0000 then -- BR, including tail calls to Kernel32
    guard (rn != 18 && rn != 31)
    return [.jump (.reg rn)]
  if w &&& 0xfffffc1f == 0xd63f0000 then -- BLR
    guard (rn != 18 && rn != 31)
    return [.set 30 next, .jump (.reg rn)]
  if w &&& 0x7c000000 == 0x14000000 then -- B, BL
    let dest := image (pc + 4 * signed (field w 0 26) 26)
    return if flag w 31 then [.set 30 next, .jump dest] else [.jump dest]
  let dest := image (pc + 4 * signed (field w 5 19) 19)
  if w &&& 0xff000010 == 0x54000000 then -- B.cond
    return [.jump (.choose (← condition (field w 0 4)) dest next)]
  if w &&& 0x7e000000 == 0x34000000 then -- CBZ, CBNZ
    let z := Expr.bin .eq (← read bits rd) (num 0)
    return [.jump (if flag w 24 then .choose z next dest else .choose z dest next)]
  none

-- Decode N:immr:imms into a repeated rotated run of ones. The highest set
-- bit of N:NOT(imms) gives the log of the repeating element width.
private def logicalMask (w bits : Nat) : Option Nat := do
  let s := field w 10 6
  let size := 2 ^ (Nat.log2 (64 * field w 22 1 + (63 - s)))
  let count := s % size + 1
  guard (2 ≤ size && size ≤ bits && count < size)
  let rot := field w 16 6 % size
  let ones := 2^count - 1
  let block := ((ones >>> rot) ||| (ones <<< (size - rot))) % 2^size
  return block * ((2^bits - 1) / (2^size - 1))

private def addSub (w bits rd : Nat) (a b : Expr) (allowsSP : Bool) :
    Option (List Effect) := do
  if flag w 29 then -- Only CMP and CMN write flags.
    guard (rd == 31)
    if flag w 30 then
      return [.set 64 (.bin .eq a b), .set 65 (.bin .eq (.bin .lt a b) (num 0))]
    let total := Expr.bin .add a b
    return [.set 64 (.bin .eq (.low bits total) (num 0)),
            .set 65 (.bin .lt (num (2^bits-1)) total)]
  guard (rd != 18 && (rd != 31 || (allowsSP && bits == 64)))
  return [.set rd (.low bits (.bin (if flag w 30 then .sub else .add) a b))]

private def immediate (pc w bits rd rn : Nat) : Option (List Effect) := do
  if w &&& 0x9f000000 == 0x90000000 then -- ADRP
    let disp := 4 * field w 5 19 + field w 29 2
    return ← write 64 rd (image (pc - pc%4096 + 4096 * signed disp 21))
  if w &&& 0x1f800000 == 0x11000000 then -- ADD/SUB immediate
    guard (rn != 18 && (rn != 31 || bits == 64))
    let src ← if rn == 31 then some (Expr.reg 31) else read bits rn
    let imm := field w 10 12 <<< (12 * field w 22 1)
    return ← addSub w bits rd src (num imm) true
  let op := field w 29 2
  if w &&& 0x1f800000 == 0x12800000 then -- MOVN, MOVZ, MOVK
    let shift := 16 * field w 21 2
    guard (shift < bits && op != 1)
    let imm := field w 5 16 <<< shift
    if op == 0 then return ← write bits rd (num (2^bits - 1 - imm))
    if op == 2 then return ← write bits rd (num imm)
    let keep := num (2^bits - 1 - (65535 <<< shift))
    return ← write bits rd (.bin .bor (.bin .band (.reg rd) keep) (num imm))
  if w &&& 0x1f800000 == 0x12000000 then -- AND, ORR, EOR, TST immediate
    let mask := num (← logicalMask w bits)
    let a ← read bits rn
    if op == 3 && rd == 31 then
      return [.set 64 (.bin .eq (.bin .band a mask) (num 0)), .set 65 (num 0)]
    guard (op != 3) -- ANDS to a nonzero register would also write flags.
    let logic := if op == 0 then Op.band else if op == 1 then Op.bor else Op.bxor
    return ← write bits rd (.bin logic a mask)
  if w &&& 0x7f800000 == 0x53000000 then -- UBFM, including LSL, LSR and UBFIZ
    let r := field w 16 6
    let s := field w 10 6
    guard (flag w 31 == flag w 22 && r < bits && s < bits)
    let src ← read bits rn
    if r ≤ s then return ← write bits rd (.low (s+1-r) (.bin .shr src (num r)))
    return ← write bits rd (.bin .shl (.low (s+1) src) (num (bits-r)))
  none

private def registerOp (w bits rd rn rm : Nat) : Option (List Effect) := do
  if w &&& 0xfffffc00 == 0x5ac00800 then -- REV Wd, Wn
    return ← write 32 rd (.reverse32 (← read 32 rn))
  if w &&& 0x7fe0ffe0 == 0x2a0003e0 then -- MOV (ORR from ZR)
    return ← write bits rd (← read bits rm)
  let a ← read bits rn
  let b ← read bits rm
  if w &&& 0x1f200000 == 0x0b000000 then -- ADD/SUB shifted register
    let kind := field w 22 2
    let count := field w 10 6
    guard (kind ≤ 1 && count < bits)
    let rhs := if count == 0 then b else
      Expr.low bits (.bin (if kind == 0 then .shl else .shr) b (num count))
    return ← addSub w bits rd a rhs false
  if w &&& 0x7fe00800 == 0x1a800000 then -- CSEL, CSINC (including CINC)
    let cond ← condition (field w 12 4)
    return ← write bits rd (.choose cond a (if flag w 10 then .bin .add b (num 1) else b))
  if w &&& 0x7fe0fc1f == 0x6a20001f then -- BICS ZR, Rn, Rm, no shift
    let invert := Expr.bin .bxor b (num (2^bits-1))
    return [.set 64 (.bin .eq (.bin .band a invert) (num 0)), .set 65 (num 0)]
  if w &&& 0x7fff0c00 == 0x5a9f0000 then -- CSINV with Rm = ZR, including CSETM
    let cond ← condition (field w 12 4)
    return ← write bits rd (.choose cond a (num (2^bits-1)))
  if w &&& 0x7fe0fc00 == 0x1ac00800 then return ← write bits rd (.bin .div a b) -- UDIV
  let product := Expr.bin .mul a b
  if w &&& 0xffe0fc00 == 0x9bc07c00 then -- UMULH
    return ← write 64 rd (.bin .shr product (num 64))
  if w &&& 0x7fe0fc00 == 0x1b007c00 then return ← write bits rd product -- MUL
  if w &&& 0x7fe08000 == 0x1b008000 then -- MSUB
    let acc ← read bits (field w 10 5)
    return ← write bits rd (.bin .sub acc (.low bits product))
  none

private def transfer (load vector : Bool) (size r : Nat) (addr : Expr) : Option Effect := do
  guard (if vector then r < 16 else r != 18 && r != 31)
  let slot := if vector then 32 + r else r
  if load then return .set slot (.load size addr)
  let src := if size == 8 then Expr.reg slot else Expr.low 32 (.reg slot)
  return .store size addr src

private def memory (w rd rn rm : Nat) : Option (List Effect) := do
  guard (rn != 18)
  let base := Expr.reg rn
  let check : List Effect := if rn == 31 then [.require (.bin .eq (.low 4 base) (num 0))] else []
  let load := flag w 22
  let vector := flag w 26
  -- Model V0..V15 as disjoint 64-bit halves in slots 32..47 and 48..63.
  -- A Q-register copy preserves tagged pointers in the slice descriptor.
  let next := fun addr => Expr.low 64 (.bin .add addr (num 8))
  if w &&& 0xff800000 == 0x3d800000 then -- LDR/STR Q, scaled unsigned offset
    guard (rd < 16)
    let addr := Expr.low 64 (.bin .add base (num (16 * field w 10 12)))
    let lo := 32 + rd
    let hi := 48 + rd
    if load then return check ++ [.set lo (.load 8 addr), .set hi (.load 8 (next addr))]
    return check ++ [.store 8 addr (.reg lo), .store 8 (next addr) (.reg hi)]
  let check := if vector && load then check ++ [.set (48 + rd) (num 0)] else check
  -- LDP/STP of two X or two D registers, signed scaled offset.
  if w &&& 0xfe000000 == 0xa8000000 || w &&& 0xfe000000 == 0x6c000000 then
    let mode := field w 23 2
    let other := field w 10 5
    guard (mode != 0 && (!load || rd != other))
    guard (mode == 2 || vector || (rn != rd && rn != other))
    let delta := 8 * signed (field w 15 7) 7
    let updated := Expr.low 64 (.bin .add base (num (delta % word)))
    let addr := if mode == 1 then base else updated
    let pre := if vector && load then check ++ [.set (48 + other) (num 0)] else check
    let pre := if mode == 2 then pre else pre ++ [.set rn updated]
    return pre ++ [← transfer load vector 8 rd addr, ← transfer load vector 8 other (next addr)]
  let scale := field w 30 2
  let size := 2^scale
  guard (!vector || scale ≥ 2) -- S and D only
  let offset : Expr → Expr := fun n => .low 64 (.bin .add base n)
  if w &&& 0x3b800000 == 0x39000000 then -- unsigned scaled immediate
    let addr := offset (num (size * field w 10 12))
    return check ++ [← transfer load vector size rd addr]
  if w &&& 0x3ba0ec00 == 0x38206800 then -- register offset with LSL
    let idx ← read 64 rm
    let addr := offset (if flag w 12 then .bin .shl idx (num scale) else idx)
    return check ++ [← transfer load vector size rd addr]
  if w &&& 0x3ba00000 == 0x38000000 then -- unscaled, pre-index or post-index
    let mode := field w 10 2
    guard (mode != 2 && (mode == 0 || vector || rd != rn))
    let updated := offset (num (signed (field w 12 9) 9))
    let access ← transfer load vector size rd (if mode == 1 then base else updated)
    return if mode == 0 then check ++ [access] else check ++ [.set rn updated, access]
  none

/-- Decode one aligned little-endian A64 instruction at its preferred virtual address. -/
def decode (pc w : Nat) : Option Insn := do
  guard (pc % 4 == 0 && pc < word && w < 2^32)
  let bits := if flag w 31 then 64 else 32
  let rd := field w 0 5
  let rn := field w 5 5
  let rm := field w 16 5
  let effects ← match field w 25 4 with
    | 4 | 6 | 12 | 14 => memory w rd rn rm
    | 5 | 13 => registerOp w bits rd rn rm
    | 8 | 9 => immediate pc w bits rd rn
    | 10 | 11 => branch pc w bits rd rn
    | 7 => do -- MOVI Vd.2S, replicated byte immediate, no shift
      guard (rd < 16 && w &&& 0xfff8fc00 == 0x0f000400)
      let imm := 32 * field w 16 3 + field w 5 5
      pure [Effect.set (32 + rd) (num (imm * 0x100000001)), .set (48 + rd) (num 0)]
    | _ => none
  return ⟨pc + 4, effects⟩

-- Controls exercise the words themselves, including relocation, wrapping
-- displacements and the conditional increment used by Clang 22's search.
#guard match decode 0x140001010 0xb0000008 with -- ADRP X8, next page
  | some ⟨_, [.set 8 (.low 64 (.lit (.image va)))]⟩ => va == 0x140002000
  | _ => false
#guard match decode 0x140001010 0x97fffffc with -- BL .-16
  | some ⟨_, [.set 30 (.lit (.image lr)), .jump (.lit (.image dest))]⟩ =>
    lr == 0x140001014 && dest == 0x140001000
  | _ => false
#guard match decode 0 0xf81f0ffe with -- STR X30, [SP, #-16]!
  | some ⟨_, [.require _, .set 31 (.low 64 (.bin .add (.reg 31) (.lit (.num n)))),
              .store 8 _ (.reg 30)]⟩ => n + 16 == word
  | _ => false
#guard match decode 0 0xf84107fe with -- LDR X30, [SP], #16
  | some ⟨_, [.require _, .set 31 (.low 64 (.bin .add (.reg 31) (.lit (.num 16)))),
              .set 30 (.load 8 (.reg 31))]⟩ => true
  | _ => false
#guard match decode 0 0x9a8c8508 with -- CSINC X8, X8, X12, HI
  | some ⟨_, [.set 8 (.low 64 (.choose (.bin .band (.reg 65) (.bin .eq (.reg 64) _))
                            (.reg 8) (.bin .add (.reg 12) (.lit (.num 1)))))]⟩ => true
  | _ => false
#guard match decode 0 0xb1000dbf with -- CMN X13, #3
  | some ⟨_, [.set 64 (.bin .eq (.low 64 _) _),
              .set 65 (.bin .lt (.lit (.num max)) (.bin .add (.reg 13) (.lit (.num 3))))]⟩ =>
    max + 1 == word
  | _ => false
#guard logicalMask 0xb201f3ea 64 == some 0xaaaaaaaaaaaaaaaa
#guard logicalMask 0x9274ce31 64 == some 0xfffffffffffff000
#guard match decode 0x140001038 0x521b0000 with -- EOR W0, W0, #32
  | some ⟨0x14000103c, [.set 0 (.low 32 (.bin .bxor (.low 32 (.reg 0)) (.lit (.num 32))))]⟩ => true
  | _ => false
#guard match decode 0 0x3dc00000 with -- LDR Q0, [X0]
  | some ⟨_, [.set 32 (.load 8 _), .set 48 (.load 8 (.low 64 (.bin .add _ (.lit (.num 8)))))]⟩ =>
    true
  | _ => false
#guard match decode 0 0x3d8003e0 with -- STR Q0, [SP]
  | some ⟨_, [.require _, .store 8 _ (.reg 32), .store 8 _ (.reg 48)]⟩ => true
  | _ => false
#guard match decode 0 0xa8c14ffe with -- LDP X30, X19, [SP], #16
  | some ⟨_, [.require _, .set 31 _, .set 30 (.load 8 (.reg 31)), .set 19 (.load 8 _)]⟩ => true
  | _ => false
#guard match decode 0 0xd61f0060 with -- BR X3 must retain the caller's link
  | some ⟨_, [.jump (.reg 3)]⟩ => true
  | _ => false
#guard [0x6a20011f, 0x5a9f0120, 0xab1802ff].all fun w => (decode 0 w).isSome
#guard (decode 2 0xd65f03c0).isNone
-- Breakpoint, reserved X18, register shift, signed index, wrong SIMD width,
-- signed condition, invalid bit mask, discarded load, duplicate LDP,
-- overlapping writeback, and a Q register outside the modeled bank.
#guard [0xd4200020, 0x52800012, 0x9ac22020, 0xb862d820, 0x4f000460,
        0x5400004b, 0xf240fc1f, 0xf940023f, 0xa9400020, 0xa8c14e7e,
        0x3dc00010].all fun w => (decode 0 w).isNone

end Windows.Arm64
