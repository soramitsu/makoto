import Std

/-!
Decoder for the AArch64 subset of the linked reconciliation batch.
An instruction position counts 32-bit words relative to the start of the
symbol. Branch destinations use that same position space. Memory offsets
are in bytes. Every successful decode must re-encode to the complete word.
-/
namespace NiuePay.A64

inductive Cond where
  | eq | ne | hs | lo | ls
  deriving Repr, DecidableEq

inductive Instr where
  | mov (dst src : Nat)
  | movImm (dst value : Nat)
  | invert (dst src : Nat)
  | shift (dst src bits : Nat)
  | mask (dst src value : Nat)
  | add (dst left right : Nat)
  | adds (dst left right : Nat)
  | adcsZero (dst left : Nat)
  | csetHs (dst : Nat)
  | inc (dst src : Nat)
  | cmp (left right : Nat)
  | cmpByteImm (src value : Nat)
  | cmn (left right : Nat)
  | cmnOne (src : Nat)
  | ccmpLs (left right : Nat)
  | ccmpByteEq (src value : Nat)
  | csincZeroEq (dst src : Nat)
  | cincEq (dst src : Nat)
  | tstOne (src : Nat)
  | cselNe (dst left right : Nat)
  | jump (dest : Nat)
  | bCond (cond : Cond) (dest : Nat)
  | cbz (narrow nonzero : Bool) (src dest : Nat)
  | tbz (src bit dest : Nat)
  | tbnz (src bit dest : Nat)
  | enter
  | leave
  | enter128
  | leave128
  | memory (load : Bool) (reg base offset : Nat)
  | pair (load : Bool) (first second base offset : Nat)
  | indexed (narrow : Bool) (dst base index : Nat)
  | ret
  deriving Repr, DecidableEq

-- Variable register operands exclude r31 except as an SP memory base.
-- ADCS with XZR and CSET have fixed zero-register fields in the encoder.
-- x18 is platform reserved.
private def reg (r : Nat) : Bool := r < 31 && r != 18

private def admissible : Instr → Bool
  | .mov d a | .invert d a | .shift d a _ | .mask d a _ | .inc d a
  | .csincZeroEq d a | .cincEq d a
  | .adcsZero d a | .cmp d a | .cmn d a | .ccmpLs d a => reg d && reg a
  | .tstOne d | .csetHs d | .movImm d _ | .cmnOne d | .cbz _ _ d _ => reg d
  | .ccmpByteEq a imm => reg a && imm < 32
  | .cmpByteImm a imm => reg a && imm < 256
  | .tbz d bit _ | .tbnz d bit _ => reg d && bit < 8
  | .cselNe d a b | .add d a b | .adds d a b | .indexed _ d a b => reg d && reg a && reg b
  | .memory _ d a _ => reg d && a != 18
  | .pair load d c a off =>
    reg d && reg c && a != 18 && (!load || d != c) && off < 512
  | .jump _ | .bCond _ _ | .enter | .leave | .enter128 | .leave128 | .ret => true

/-- Sign extension of the displacement, in words. Reject a target before
the beginning of the function. Natural subtraction would clamp such
a target to the first instruction. The code reader checks the upper bound. -/
def target (pc imm sign : Nat) : Option Nat :=
  if imm < sign then some (pc + imm)
  else if sign + sign ≤ pc + imm then some (pc + imm - (sign + sign))
  else none

theorem target_exact {pc imm sign dest : Nat} (h : target pc imm sign = some dest) :
    (imm < sign ∧ dest = pc + imm) ∨
    (sign ≤ imm ∧ dest + (sign + sign) = pc + imm) := by
  unfold target at h
  split at h
  · exact .inl ⟨by assumption, (Option.some.inj h).symm⟩
  split at h
  · have := Option.some.inj h
    omega
  contradiction

-- Propose operands using the high byte and the relevant fields only.
-- Unused bits, fixed register fields and sub-opcodes are checked separately
-- by reassembling the whole word in encode.
private def propose (pc w : Nat) : Option Instr :=
  let op := w / 0x1000000
  let d := w % 32
  let a := w / 32 % 32
  let b := w / 65536 % 32
  let c := w / 1024 % 32
  let off19 := w / 32 % 0x80000
  let load := w / 0x400000 % 2 == 1
  if op == 0xa9 then some (.pair load d c a (w / 32768 % 128 * 8))
  else if op == 0xf9 then some (.memory load d a (w / 1024 % 4096 * 8))
  else if op == 0xf8 || op == 0x38 then some (.indexed (op == 0x38) d a b)
  else if op == 0xaa then
    some (if w / 0x200000 % 2 == 1 then .invert d b else .mov d b)
  else if op == 0x52 || op == 0xd2 then some (.movImm d (w / 32 % 65536))
  else if op == 0x92 then some (.movImm d 18446744073709551615)
  else if op == 0xeb then some (.cmp a b)
  else if op == 0x54 then
    let cond := if d == 0 then Cond.eq else if d == 1 then .ne else if d == 2 then .hs
                else if d == 3 then .lo else .ls
    (target pc off19 0x40000).map (.bCond cond)
  else if op == 0x34 || op == 0x35 || op == 0xb4 || op == 0xb5 then
    (target pc off19 0x40000).map (.cbz (op < 128) (op % 2 == 1) d)
  else if w / 0x4000000 == 5 then (target pc (w % 0x4000000) 0x2000000).map .jump
  else if op == 0x36 then
    (target pc (w / 32 % 0x4000) 0x2000).map (.tbz d (w / 0x80000 % 32))
  else if op == 0x37 then
    (target pc (w / 32 % 0x4000) 0x2000).map (.tbnz d (w / 0x80000 % 32))
  else if w == 0x910203ff then some .leave128
  else if op == 0x91 then some (if d == 31 then .leave else .inc d a)
  else if op == 0x8b then some (.add d a b)
  else if op == 0xab then some (if d == 31 then .cmn a b else .adds d a b)
  else if op == 0xba then some (.adcsZero d a)
  else if op == 0x1a then some (.csetHs d)
  else if op == 0xb1 then some (.cmnOne a)
  else if op == 0x71 then some (.cmpByteImm a (w / 1024 % 4096))
  else if op == 0x12 then some (.mask d a (if c == 1 then 3 else if c == 2 then 7 else 15))
  else if op == 0x7a then some (.ccmpByteEq a b)
  else if op == 0x72 then some (.tstOne a)
  else if op == 0x9a then
    some (if b == 31 then .csincZeroEq d a else if c == 5 then .cincEq d a else .cselNe d a b)
  else if op == 0xd3 then some (.shift d a (w / 65536 % 64))
  else if op == 0xfa then some (.ccmpLs a b)
  else if op == 0xd1 then some (if w == 0xd10203ff then .enter128 else .enter)
  else if op == 0xd6 then some .ret
  else none

private def delta (pc dest n : Nat) : Nat := (dest + n - pc) % n

private def condBits : Cond → Nat
  | .eq => 0
  | .ne => 1
  | .hs => 2
  | .lo => 3
  | .ls => 9

/-- Reassemble the supported operands. The width bit distinguishes the
two unshifted MOVZ encodings, which write the same zero-extended literal.
MOVN is admitted only for 64-bit all ones. The fixed SP adjustments are
112 or 128 bytes. Pair transfers are nonnegative offset mode without writeback. -/
def encode (pc : Nat) (wide : Bool) : Instr → Nat
  | .mov d b => 0xaa0003e0 + 65536*b + d
  | .movImm d value =>
    if value == 18446744073709551615 then 0x92800000 + d
    else (if wide then 0xd2800000 else 0x52800000) + 32*value + d
  | .invert d b => 0xaa2003e0 + 65536*b + d
  | .shift d a bits => 0xd340fc00 + 65536*bits + 32*a + d
  | .mask d a value =>
    (if value == 3 then 0x12000400 else if value == 7 then 0x12000800 else 0x12000c00)
      + 32*a + d
  | .add d a b => 0x8b000000 + 65536*b + 32*a + d
  | .adds d a b => 0xab000000 + 65536*b + 32*a + d
  | .adcsZero d a => 0xba1f0000 + 32*a + d
  | .csetHs d => 0x1a9f37e0 + d
  | .inc d a => 0x91000400 + 32*a + d
  | .cmp a b => 0xeb00001f + 65536*b + 32*a
  | .cmpByteImm a value => 0x7100001f + 1024*value + 32*a
  | .cmn a b => 0xab00001f + 65536*b + 32*a
  | .cmnOne a => 0xb100041f + 32*a
  | .ccmpLs a b => 0xfa409000 + 65536*b + 32*a
  | .ccmpByteEq a v => 0x7a400800 + 65536*v + 32*a
  | .tstOne a => 0x7200001f + 32*a
  | .csincZeroEq d a => 0x9a9f0400 + 32*a + d
  | .cincEq d a => 0x9a801400 + 65536*a + 32*a + d
  | .cselNe d a b => 0x9a801000 + 65536*b + 32*a + d
  | .jump dest => 0x14000000 + delta pc dest 0x4000000
  | .bCond cond dest => 0x54000000 + 32 * delta pc dest 0x80000 + condBits cond
  | .cbz narrow nonzero d dest =>
    (if narrow then 0x34000000 else 0xb4000000) + (if nonzero then 0x1000000 else 0)
    + 32 * delta pc dest 0x80000 + d
  | .tbz d bit dest => 0x36000000 + 0x80000*bit + 32 * delta pc dest 0x4000 + d
  | .tbnz d bit dest => 0x37000000 + 0x80000*bit + 32 * delta pc dest 0x4000 + d
  | .enter128 => 0xd10203ff
  | .leave128 => 0x910203ff
  | .enter => 0xd101c3ff
  | .leave => 0x9101c3ff
  | .memory load d a off =>
    (if load then 0xf9400000 else 0xf9000000) + 1024*(off / 8) + 32*a + d
  | .pair load d c a off =>
    (if load then 0xa9400000 else 0xa9000000) + 32768*(off / 8) + 1024*c + 32*a + d
  | .indexed narrow d a b =>
    (if narrow then 0x38606800 else 0xf8607800) + 65536*b + 32*a + d
  | .ret => 0xd65f03c0

def decode (pc word : Nat) : Option Instr :=
  match propose pc word with
  | none => none
  | some i =>
    if admissible i && encode pc (word ≥ 0x80000000) i == word then some i else none

theorem roundTrip {pc word : Nat} {i : Instr} (h : decode pc word = some i) :
    encode pc (word ≥ 0x80000000) i = word := by
  unfold decode at h
  split at h
  · contradiction
  split at h
  · rename_i good
    cases Option.some.inj h
    exact eq_of_beq (Bool.and_eq_true_iff.mp good).2
  contradiction

-- Exercise sign extension at the first word, on both loop paths and
-- on an out-of-function jump. A target below zero must not wrap or clamp.
example : decode 1 0x17ffffff = some (.jump 0) := by decide +kernel
example : decode 0 0x17ffffff = none := by decide +kernel
example : decode 108 0x54fffa21 = some (.bCond .ne 61) := by decide +kernel
example : decode 131 0x54fff663 = some (.bCond .lo 54) := by decide +kernel

-- In particular, reserved condition bits, shifts on register operands,
-- negative pair offsets, aliased LDP destinations, out-of-byte tests and
-- uses of platform register x18 are outside this model.
example : decode 1 0x54000010 = none := by decide +kernel
example : decode 1 0x8b080788 = none := by decide +kernel
example : decode 1 0xa97f7bfd = none := by decide +kernel
example : decode 1 0xa94677fd = none := by decide +kernel
example : decode 1 0x710401df = none := by decide +kernel
example : decode 1 0x36400034 = none := by decide +kernel
example : decode 1 0xaa0103f2 = none := by decide +kernel

-- A low and high limb addition, materialized carry and both branch polarities.
example : decode 0 0xd10203ff = some .enter128 := by decide +kernel
example : decode 84 0xab1403db = some (.adds 27 30 20) := by decide +kernel
example : decode 85 0xba1f02bc = some (.adcsZero 28 21) := by decide +kernel
example : decode 86 0x1a9f37ef = some (.csetHs 15) := by decide +kernel
example : decode 87 0x3700068f = some (.tbnz 15 0 139) := by decide +kernel
example : decode 132 0x3607f68b = some (.tbz 11 0 56) := by decide +kernel
example : decode 171 0x910203ff = some .leave128 := by decide +kernel

-- Shifted ADDS, ADCS with a nonzero source, the opposite CSET condition,
-- and a 32-bit stack adjustment are outside this fragment.
example : decode 84 0xab1407db = none := by decide +kernel
example : decode 85 0xba1e02bc = none := by decide +kernel
example : decode 86 0x1a9f27ef = none := by decide +kernel
example : decode 171 0x110203ff = none := by decide +kernel

-- The alternate CCMP flags must be zero. CINC is the CSINC alias
-- with matching source operands and the inverted condition.
example : decode 67 0x7a440bc0 = some (.ccmpByteEq 30 4) := by decide +kernel
example : decode 67 0x7a440bc4 = none := by decide +kernel
example : decode 156 0x9a891521 = some (.cincEq 1 9) := by decide +kernel
example : decode 156 0x9a881521 = none := by decide +kernel
example : decode 152 0x9a8f0161 = none := by decide +kernel
example : decode 151 0x7200053f = none := by decide +kernel

end NiuePay.A64
