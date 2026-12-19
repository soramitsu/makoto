import LinkedMach

/-!
The measured links use LC_DYLD_INFO_ONLY and ordinary 8-byte pointers.
Accept only the opcode subset present in this layout. Check every run
against the two writable segments. No direct call target needs a bound
external symbol. We do not resolve the data pointers themselves.
-/
namespace NiuePay.Mach
set_option autoImplicit false
set_option maxRecDepth 16384

def validRun (seg off count skip : Nat) : Bool :=
  (seg == 2 || seg == 3) && off % 8 == 0 && skip % 8 == 0 &&
  0 < count && off + (8+skip)*count ≤ 0x4000

def location (seg off skip i : Nat) :=
  (if seg = 2 then 0x5c000 else 0x60000) + off + (8+skip)*i

theorem contained {seg off count skip i : Nat}
    (ok : validRun seg off count skip = true) (h : i < count) :
    0x5c000 ≤ location seg off skip i ∧ location seg off skip i + 8 ≤ 0x64000 := by
  simp only [validRun, Bool.and_eq_true, decide_eq_true_eq] at ok
  have lim := Nat.mul_le_mul_left (8+skip) (show i+1 ≤ count from h)
  rw [Nat.mul_succ] at lim
  unfold location
  split <;> omega

structure Cursor where
  pc : Nat
  seg : Nat
  off : Nat
  total : Nat

def patch (c : Cursor) (pc count skip : Nat) : Option Cursor := do
  guard (validRun c.seg c.off count skip)
  return ⟨pc, c.seg, c.off + (8+skip)*count, c.total + count⟩

def rebaseOp (f : Reader) (c : Cursor) : Option Cursor := do
  let b := f c.pc
  let next := c.pc+1
  let imm := b % 16
  match b / 16 with
  | 2 =>
    guard (imm = 2 ∨ imm = 3)
    let (offset, p) ← uleb f next
    return ⟨p, imm, offset, c.total⟩
  | 4 => return {c with pc := next, off := c.off + 8*imm}
  | 5 => patch c next imm 0
  | 6 =>
    guard (imm = 0)
    let (count, p) ← uleb f next
    patch c p count 0
  | 7 =>
    guard (imm = 0)
    let (skip, p) ← uleb f next
    patch c p 1 skip
  | 8 =>
    guard (imm = 0)
    let (count, p) ← uleb f next
    let (skip, q) ← uleb f p
    patch c q count skip
  | _ => none

def rebase (f : Reader) : Nat → Cursor → Bool
  | 0, c => c.pc == 409780 && u32 f c.pc == 0 && c.total == 636
  | fuel+1, c =>
    match rebaseOp f c with
    | none => false
    | some next => rebase f fuel next

-- The eager stream has two symbols. Decode both destination operands.
-- C0 writes four pointers with a skip of 16, then 90 writes one more.
def eager (f : Reader) : Bool :=
  bytes f 409784 [0x11,0x40] && name f 409786 "__tlv_bootstrap" &&
  bytes f 409802 [0x51,0x73] && uleb f 409804 == some (3072,409806) &&
  bytes f 409806 [0xc0,4,16,0x90,0x40] &&
  validRun 3 3072 4 16 && validRun 3 (3072+(8+16)*4) 1 0 &&
  name f 409811 "dyld_stub_binder" && f 409828 == 0x72 &&
  uleb f 409829 == some (9488,409831) && f 409831 == 0x90 &&
  validRun 2 9488 1 0 && u64 f 409832 == 0

def skipName (f : Reader) : Nat → Nat → Option Nat
  | 0, _ => none
  | left+1, p => if f p = 0 then some (p+1) else skipName f left (p+1)

-- Each lazy bind starts at a new segment-relative address and ends in
-- DO_BIND, DONE. The stream has no inherited pointer or addend state.
def lazyBinds (f : Reader) : Nat → Nat → Bool
  | 0, p => p == 411411 && bytes f p [0,0,0,0,0]
  | left+1, p =>
    f p == 0x73 &&
    match uleb f (p+1) with
    | none => false
    | some (off,q) =>
      off == (71-left)*8 && validRun 3 off 1 0 &&
      bytes f q [0x11,0x40] && f (q+2) != 0 &&
      match skipName f 64 (q+2) with
      | none => false
      | some r => bytes f r [0x90,0] && lazyBinds f left (r+2)

def fixups (f : Reader) : Bool :=
  words f 1680 10 == [409600,184,409784,56,0,0,409840,1576,411416,288] &&
  f 409600 == 0x11 && rebase f 119 ⟨409601, 0, 0, 0⟩ &&
  eager f && lazyBinds f 72 409840

#print axioms contained
end NiuePay.Mach
