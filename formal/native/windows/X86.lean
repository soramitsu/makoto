/- Byte decoder for the x64 Windows entry and runtime. Only the modeled
   operand forms are accepted. Unknown flags cannot decide a branch. -/
import Windows

namespace Windows.X86

private def lit (n : Nat) : Expr := .lit (.num n)
private def image (pc : Nat) : Expr := .lit (.image pc)
private def unknown : Expr := .lit .unknown
private def sp : Expr := .reg 4
private def z : Expr := .reg 64
private def c : Expr := .reg 65
private def o : Expr := .reg 66

private def flags (zero carry overflow : Expr) : List Effect :=
  [.set 64 zero, .set 65 carry, .set 66 overflow]

private def condCode (cc : Nat) : Option Expr :=
  match cc with
  | 0 => some o
  | 1 => some (.bin .eq o (lit 0))
  | 2 => some c
  | 3 => some (.bin .eq c (lit 0))
  | 4 => some z
  | 5 => some (.bin .eq z (lit 0))
  | 6 => some (.bin .bor z c)
  | 7 => some (.bin .eq (.bin .bor z c) (lit 0))
  | _ => none

-- The cursor counts all bytes, including prefixes, ModR/M, SIB and any
-- immediate. RIP-relative operands use the PC after the entire instruction.
private structure Cursor where
  pc : Nat
  bytes : List Nat

private abbrev Parse := StateT Cursor Option

private def byte : Parse Nat := fun s => do
  let b :: bs := s.bytes | none
  guard (b < 256)
  return (b, ⟨s.pc + 1, bs⟩)

private def immediate (bits : Nat) (extendTo : Nat := 0) : Parse Nat := do
  let mut n := 0
  for i in [:bits / 8] do n := n + ((← byte) <<< (8*i))
  if bits < extendTo && n ≥ 2^(bits-1) then
    return n + 2^extendTo - 2^bits
  return n

private inductive Operand where
  | reg (i : Nat)
  | mem (addr : Expr)
  | rip (disp : Nat)

private def Operand.read (x : Operand) (bits pc : Nat) : Expr :=
  match x with
  | .reg i => if bits < 64 then .low bits (.reg i) else .reg i
  | .mem a => .load (bits / 8) a
  | .rip d => .load (bits / 8) (image ((pc + d) % word))

private def Operand.write (x : Operand) (bits pc : Nat) (v : Expr) : Effect :=
  match x with
  | .reg i => .set i (if bits < 32 then .merge bits (.reg i) v else v)
  | .mem a => .store (bits / 8) a v
  | .rip d => .store (bits / 8) (image ((pc + d) % word)) v

private def Operand.addr (x : Operand) (pc : Nat) : Option Expr :=
  match x with
  | .reg _ => none
  | .mem a => some a
  | .rip d => some (image ((pc + d) % word))

private def Operand.isReg (x : Operand) (i : Nat) : Bool :=
  match x with
  | .reg j => i == j
  | _ => false

-- Return the REX.R-extended reg field and the r/m operand. No address-size
-- override, segment-relative addressing or baseless SIB is admitted.
private def modRM (rex : Nat) : Parse (Nat × Operand) := do
  let m ← byte
  let mode := m / 64
  let field := m / 8 % 8 + (rex / 4 % 2) * 8
  let rm := m % 8
  let extra := rex % 2 * 8
  if mode == 3 then return (field, .reg (rm + extra))
  if mode == 0 && rm == 5 then return (field, .rip (← immediate 32 64))
  let mut addr := Expr.reg (rm + extra)
  if rm == 4 then
    let sib ← byte
    let base := sib % 8
    guard (mode != 0 || base != 5)
    addr := .reg (base + extra)
    let index := sib / 8 % 8 + (rex / 2 % 2) * 8
    if index != 4 then
      let scale := 2^(sib / 64)
      let offset := if scale == 1 then Expr.reg index else .bin .mul (.reg index) (lit scale)
      addr := .bin .add addr offset
  if mode != 0 then
    let disp ← immediate (if mode == 1 then 8 else 32) 64
    if disp != 0 then addr := .bin .add addr (lit disp)
  return (field, .mem (.low 64 addr))

private def push (v : Expr) : List Effect :=
  let dst := Expr.bin .sub sp (lit 8)
  [.store 8 dst v, .set 4 dst]

private def pop : Effect := .set 4 (.low 64 (.bin .add sp (lit 8)))

private def wide (dividing : Bool) (bits : Nat) (b : Expr) : List Effect :=
  let a := Expr.low bits (.reg 0)
  if dividing then
    let hi := Expr.low bits (.reg 2)
    let n := Expr.bin .add (.bin .shl hi (lit bits)) a
    -- Nonzero divisor and a quotient fitting in one register.
    [.require (.bin .lt hi b), .set 0 (.bin .div n b), .set 2 (.bin .mod n b)] ++
      flags unknown unknown unknown
  else
    let n := Expr.bin .mul a b
    let hi := Expr.bin .shr n (lit bits)
    let overflow := Expr.bin .lt (lit 0) hi
    [.set 0 (.low bits n), .set 2 hi] ++ flags unknown overflow overflow

-- Group 1 arithmetic codes are shared by register and immediate forms.
-- The extra code 8 denotes TEST, which clears CF and OF without a store.
private def alu (kind bits pc : Nat) (dst : Operand) (rhs : Expr)
    (sameReg : Bool := false) : Option (List Effect) := do
  let lhs := dst.read bits pc
  let write := dst.write bits pc
  match kind with
  | 0 | 5 | 7 =>
    let v := Expr.low bits (.bin (if kind == 0 then .add else .sub) lhs rhs)
    let carry := if kind == 0 then Expr.bin .lt v lhs else .bin .lt lhs rhs
    return (if kind == 7 then [] else [write v]) ++ flags (.bin .eq v (lit 0)) carry unknown
  | 2 =>
    let sum := Expr.bin .add (.bin .add lhs rhs) c
    let v := Expr.low bits sum
    let carry := Expr.bin .lt (lit (2^bits - 1)) sum
    return write v :: flags (.bin .eq v (lit 0)) carry unknown
  | 3 =>
    guard sameReg
    let v := Expr.low bits (.bin .sub (lit 0) c)
    return write v :: flags (.bin .eq v (lit 0)) c (lit 0)
  | 1 | 4 | 6 | 8 =>
    let op := if kind == 1 then Op.bor else if kind == 6 then .bxor else .band
    let v := if sameReg then (if kind == 6 then lit 0 else lhs) else .bin op lhs rhs
    return (if kind == 8 then [] else [write v]) ++ flags (.bin .eq v (lit 0)) (lit 0) (lit 0)
  | _ => none

private def instruction : Parse (List Effect) := do
  let first ← byte
  let short := first == 0x66
  let p ← if short then byte else pure first
  let rex := if 0x40 ≤ p && p < 0x50 then p else 0
  let op ← if rex == 0 then pure p else byte
  let op ← if op == 0x0f then pure (0xf00 + (← byte)) else pure op
  guard (!short || (rex < 0x48 && op ∈ [0x89, 0x8b, 0xc7]))
  let width := if rex ≥ 0x48 then 64 else if short then 16 else 32
  let idx := op % 8 + rex % 2 * 8
  if 0xfc8 ≤ op && op < 0xfd0 then -- BSWAP r32, register selected by opcode and REX.B
    guard (width == 32 && idx != 4)
    return [.set idx (.reverse32 (.low 32 (.reg idx)))]
  if op == 0xc3 then return [.jump (.load 8 sp), pop]
  if 0x50 ≤ op && op < 0x58 then return push (.reg idx)
  if 0x58 ≤ op && op < 0x60 then
    guard (idx != 4)
    return [.set idx (.load 8 sp), pop]
  if op ∈ [0xe8, 0xe9, 0xeb] || op / 16 == 7 || op / 16 == 0xf8 then
    let d ← immediate (if op == 0xeb || op / 16 == 7 then 8 else 32) 64
    let pc := (← get).pc
    let target := image ((pc + d) % word)
    if op == 0xe8 then return push (image pc) ++ [.jump target]
    if op == 0xe9 || op == 0xeb then return [.jump target]
    let cond ← liftM (condCode (op % 16))
    return [.jump (.choose cond target (image pc))]
  if op / 16 == 0xb then
    let bits := if op < 0xb8 then 8 else width
    guard (bits != 8 || rex != 0 || idx < 4)
    let imm ← immediate bits
    return [(Operand.reg idx).write bits (← get).pc (lit imm)]
  if op == 0x3c || op == 0x3d then
    let bits := if op == 0x3c then 8 else width
    let imm ← immediate (min bits 32) bits
    return ← liftM (alu 7 bits (← get).pc (.reg 0) (lit imm))

  let (r, rm) ← modRM rex
  let reg := Operand.reg r
  let bits := if op ∈ [0x00, 0x02, 0x08, 0x28, 0x80, 0x84, 0x88, 0x8a, 0xc6, 0xf6, 0xf94, 0xf95] then 8 else width
  -- AH through BH require a distinct slice of the register. The fixture
  -- bytes use only low-byte registers, including SPL..DIL with a REX prefix.
  if rex == 0 then
    if bits == 8 || op == 0xfb6 then
      if let .reg i := rm then guard (i < 4)
    if op ∈ [0x00, 0x02, 0x08, 0x28, 0x84, 0x88, 0x8a] then guard (r < 4)
  let immBits := match op with
    | 0x6b | 0x80 | 0x83 | 0xc1 | 0xc6 | 0xf6 => 8
    | 0x69 | 0x81 | 0xc7 => min bits 32
    | _ => 0
  let imm ← immediate immBits (if immBits == 0 then 0 else bits)
  let pc := (← get).pc
  let lhs := reg.read bits pc
  let rhs := rm.read bits pc
  let write := rm.write bits pc
  match op with
  | 0x88 | 0x89 => return [write lhs]
  | 0x8a | 0x8b => return [reg.write bits pc rhs]
  | 0xc6 | 0xc7 =>
    guard (r == 0)
    return [write (lit imm)]
  | 0xfb6 | 0xfb7 => return [.set r (rm.read (if op == 0xfb6 then 8 else 16) pc)]
  | 0x8d =>
    let addr ← liftM (rm.addr pc)
    return [.set r (if bits == 64 then addr else .low 32 addr)]
  | 0xf10 | 0xf11 | 0xf28 | 0xf29 =>
    -- Represent each XMM register as two 64-bit lanes so a copied slice
    -- preserves its tagged pointer and its numeric length independently.
    let addr ← liftM (rm.addr pc)
    let hi := Expr.low 64 (.bin .add addr (lit 8))
    let move := fun i a => if op % 2 == 0 then Effect.set i (.load 8 a)
                           else .store 8 a (.reg i)
    let check := if op ≥ 0xf28 then [Effect.require (.bin .eq (.low 4 addr) (lit 0))] else []
    return check ++ [move (32+r) addr, move (48+r) hi]
  | 0xff =>
    match r with
    | 0 | 1 =>
      let v := Expr.low bits (.bin (if r == 0 then .add else .sub) rhs (lit 1))
      return write v :: flags (.bin .eq v (lit 0)) c unknown
    | 2 => return push (image pc) ++ [.jump (rm.read 64 pc)]
    | 4 => return [.jump (rm.read 64 pc)] -- tail call through the import table
    | _ => failure
  | 0xf94 | 0xf95 =>
    guard (r == 0)
    return [write (← liftM (condCode (op % 16)))]
  | 0xf43 | 0xf44 | 0xf45 =>
    -- CMOV from memory must load unconditionally. Only registers here.
    let .reg _ := rm | failure
    let cond ← liftM (condCode (op % 16))
    return [.set r (.choose cond rhs lhs)]
  | 0xc1 | 0xd1 =>
    let count := if op == 0xd1 then 1 else imm % bits
    guard (r == 5 && count != 0)
    let v := Expr.bin .shr rhs (lit count)
    let carry := Expr.low 1 (.bin .shr rhs (lit (count-1)))
    let overflow := if count == 1 then Expr.bin .shr rhs (lit (bits-1)) else unknown
    return write v :: flags (.bin .eq v (lit 0)) carry overflow
  | 0xf7 =>
    if r == 3 then
      let v := Expr.low bits (.bin .sub (lit 0) rhs)
      let overflow := Expr.bin .eq rhs (lit (2^(bits-1)))
      return write v :: flags (.bin .eq v (lit 0)) (.bin .lt (lit 0) rhs) overflow
    guard (r == 4 || r == 6)
    return wide (r == 6) bits rhs
  | 0x69 | 0x6b | 0xfaf =>
    let product := if op == 0xfaf then Expr.bin .mul lhs rhs else .bin .mul rhs (lit imm)
    return .set r (.low bits product) :: flags unknown unknown unknown
  | 0x80 | 0x81 | 0x83 =>
    guard (r < 8)
    liftM (alu r bits pc rm (lit imm))
  | 0xf6 =>
    guard (r == 0)
    liftM (alu 8 bits pc rm (lit imm))
  | 0x00 | 0x01 | 0x08 | 0x09 | 0x19 | 0x21 | 0x28 | 0x29 | 0x31 | 0x39 | 0x84 | 0x85 =>
    liftM (alu (if op ≥ 0x84 then 8 else op / 8) bits pc rm lhs (rm.isReg r))
  | 0x02 | 0x03 => liftM (alu 0 bits pc reg rhs)
  | 0x3b => liftM (alu 7 bits pc reg rhs)
  | _ => failure

-- LLVM alignment padding includes redundant 66 prefixes and a CS override
-- before the long 0f 1f /0 forms. These do not access their nominal memory.
private def padding (bytes : List Nat) : Option Nat := do
  let tail := bytes.dropWhile (· == 0x66)
  let n := bytes.length - tail.length
  match tail with
  | 0x90 :: _ => return n + 1
  | 0x0f :: 0x1f :: 0 :: _ => return n + 3
  | 0x0f :: 0x1f :: 0x40 :: 0 :: _ => return n + 4
  | 0x0f :: 0x1f :: 0x44 :: 0 :: 0 :: _ => return n + 5
  | 0x0f :: 0x1f :: 0x80 :: 0 :: 0 :: 0 :: 0 :: _ => return n + 7
  | 0x0f :: 0x1f :: 0x84 :: 0 :: 0 :: 0 :: 0 :: 0 :: _ => return n + 8
  | 0x2e :: 0x0f :: 0x1f :: 0x84 :: 0 :: 0 :: 0 :: 0 :: 0 :: _ => return n + 9
  | _ => none

/-- Decode a single instruction. Refuse truncated operands and any instruction
    that crosses the architectural 15-byte limit. -/
def decode (pc : Nat) (bytes : List Nat) : Option Insn := do
  guard (pc + 15 < word)
  let window := bytes.take 15
  if let some n := padding window then return ⟨pc+n, []⟩
  let (effects, after) ← instruction.run ⟨pc, window⟩
  return ⟨after.pc, effects⟩

-- Verify the return address and IAT address for CALL [RIP + 16].
#guard match decode 0x140001000 [0xff, 0x15, 16, 0, 0, 0] with
  | some ⟨next, [.store 8 _ (.lit (.image ret)), .set 4 _, .jump (.load 8 (.lit (.image slot)))]⟩ =>
    next == 0x140001006 && ret == next && slot == next + 16
  | _ => false

-- MOV CL,1 preserves the other bits; MOV R8,-2 sign-extends the dword.
#guard match decode 0 [0xb1, 1], decode 0 [0x49, 0xc7, 0xc0, 254, 255, 255, 255] with
  | some ⟨2, [.set 1 (.merge 8 (.reg 1) (.lit (.num 1)))]⟩,
    some ⟨7, [.set 8 (.lit (.num n))]⟩ => n == word - 2
  | _, _ => false

-- CMOVNE EAX,EDI selects on !ZF. SUB SIL,AL updates just the low byte.
#guard match decode 0 [0x0f, 0x45, 0xc7], decode 0 [0x40, 0x28, 0xc6] with
  | some ⟨3, [.set 0 (.choose (.bin .eq (.reg 64) (.lit (.num 0))) (.low 32 (.reg 7)) _)]⟩,
    some ⟨3, .set 6 (.merge 8 _ (.low 8 (.bin .sub _ (.low 8 (.reg 0))))) :: _⟩ => true
  | _, _ => false

-- DIV ESI must prove EDX < ESI before either result is used.
#guard match decode 0 [0xf7, 0xf6] with
  | some ⟨2, .require (.bin .lt (.low 32 (.reg 2)) (.low 32 (.reg 6))) :: _⟩ => true
  | _ => false

-- A slice copy uses an unaligned load and an aligned store. The latter
-- requires a 16-byte boundary before its two lanes can reach memory.
#guard match decode 0 [0x0f, 0x10, 1], decode 0 [0x0f, 0x29, 1] with
  | some ⟨3, [.set 32 (.load 8 _), .set 48 (.load 8 _)]⟩,
    some ⟨3, [.require (.bin .eq (.low 4 _) _), .store 8 _ (.reg 32), .store 8 _ (.reg 48)]⟩ => true
  | _, _ => false

#guard ([[0xcc], [0x0f, 5], [0x5c], [0xb4, 1],                      -- trap, syscall, POP RSP, AH
         [0x64, 0x8b, 1], [0x67, 0x8b, 1], [0x0f, 0x44, 1], [0x0f, 0x45, 1], [0x28, 0xc6], -- FS, addr32, CMOV from memory
         [0xe8, 0, 0, 0], [0x49, 0x8b, 4], [0x41, 0xb8, 1, 2, 3],   -- truncated branch, SIB, immediate
         [0x48, 0xc1, 0xe8, 64], [0x49, 0xf7, 0xfe],                -- zero shift count, signed division
         [0x100], List.replicate 15 0x66 ++ [0x90]] : List (List Nat)).all
           fun bs => (decode 0 bs).isNone

end Windows.X86
