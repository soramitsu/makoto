import Std.Tactic

namespace Norito.Release.Crc16
set_option linter.unusedVariables false
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

inductive Op where
  | next | desc | bounds | cmp (k : Nat) | sub (k : Nat) (flags : Bool)
  | branch (cc target : Nat) | cbz (target : Nat) | jump (target : Nat)
  | ret | bad
  deriving BEq, DecidableEq, Repr

private def branchTarget (pc bits imm : Nat) : Option Nat :=
  if imm < 2^(bits-1) then some (pc+imm)
  else if 2^bits-imm ≤ pc then some (pc-(2^bits-imm)) else none

-- The scalar remaining-length register changes from X1 to X9 on the long path.
-- All overlapping SIMD register numbers refer to an independent register file.
def decode (pc w : Nat) : Op := Id.run do
  let rd := w%32
  let rn := (w/32)%32
  let count := if 0xe8/4 < pc ∧ pc < 0x2bc/4 then 9 else 1
  let imm := w/1024%4096
  let high := w &&& 0xffc00000
  if w = 0xd65f03c0 then return .ret
  if pc = 0 ∧ w = 0xa940200b then return .desc
  if pc = 1 ∧ w = 0xeb08003f then return .bounds
  if w &&& 0xff000010 = 0x54000000 then
    return ((branchTarget pc 19 (w/32%2^19)).map (.branch (w%16))).getD .bad
  if w &&& 0xff000000 = 0xb4000000 ∧ rd = count then
    return ((branchTarget pc 19 (w/32%2^19)).map .cbz).getD .bad
  if w &&& 0xfc000000 = 0x14000000 then
    return ((branchTarget pc 26 (w%2^26)).map .jump).getD .bad
  if high = 0xf1000000 ∧ rn = count ∧ rd = 31 then return .cmp imm
  if (high = 0xd1000000 ∨ high = 0xf1000000) ∧ rn = count ∧
     (rd = count ∨ (pc = 0xe8/4 ∧ rd = 9)) then return .sub imm (high = 0xf1000000)
  -- Non-control opcodes are taken from the separately checked affine CRC machine.
  -- Check every integer destination, including post-incremented load bases.
  let vector := (w &&& 0xfffffc00) ∈ [0x4e181c00,0x9e670000,0x4e080c00,0x4e200800] ∨
                w &&& 0xffe08400 = 0x6e000000 ∨ w &&& 0xbfe0fc00 = 0x0ee0e000 ∨
                w &&& 0xffe0fc00 = 0x6e201c00 ∨ high = 0xfd400000
  if vector then return .next
  let safe (r : Nat) := r ≠ count ∧ r < 19
  let post := w &&& 0xffe00c00
  if post = 0x3cc00400 ∧ safe rn then return .next
  if post = 0x38400400 ∧ safe rn ∧ safe rd ∧ rd ≠ rn then return .next
  let scalar := high ∈ [0x91000000,0xf9400000,0x39400000,0x79400000] ∨
                (w &&& 0xffe0fc00) ∈ [0x78607800,0x78605800,0x8b204400,0x8b000400,0x0e003c00] ∨
                w &&& 0x9f000000 = 0x90000000 ∨ w &&& 0xffe00000 = 0x52800000 ∨
                (w &&& 0xff800000) ∈ [0x12000000,0xd2000000] ∨ w &&& 0xff200000 = 0x4a000000
  if scalar ∧ safe rd then return .next
  return .bad

inductive State where
  | live (pc remaining flagL flagR : Nat)
  | returned | fault
  deriving DecidableEq, Repr

abbrev Program := Nat → Op

-- 'extent' is the length word loaded by LDP at entry. The flags carry the two
-- operands of the last unsigned comparison; NE/LO/HI/LS observe its NZCV bits.
def step (code : Program) (extent : Nat) : State → State
  | .returned => .returned
  | .fault => .fault
  | .live pc n a b =>
    match code pc with
    | .next | .desc => .live (pc+1) n a b
    | .bounds => .live (pc+1) n n extent
    | .cmp k => .live (pc+1) n n k
    | .sub k set =>
      let n' := if k ≤ n then n-k else 2^64+n-k
      .live (pc+1) n' (if set then n else a) (if set then k else b)
    | .branch cc t =>
      let take := match cc with
        | 1 => decide (a ≠ b)
        | 3 => decide (a < b)
        | 8 => decide (b < a)
        | 9 => decide (a ≤ b)
        | _ => false
      if cc ∈ [1,3,8,9] then .live (if take then t else pc+1) n a b else .fault
    | .cbz t => .live (if n=0 then t else pc+1) n a b
    | .jump t => .live t n a b
    | .ret => .returned
    | .bad => .fault

def walk (code : Program) (extent : Nat) : Nat → State → State
  | 0,s => s
  | k+1,s => walk code extent k (step code extent s)

theorem walk_add (code : Program) (len a b : Nat) (s : State) :
    walk code len (a+b) s = walk code len b (walk code len a s) := by
  induction a generalizing s with
  | zero => simp [walk]
  | succ a h => simp [Nat.succ_add,walk,h]

def Returns (code : Program) (len : Nat) (s : State) := ∃ k, walk code len k s = .returned

theorem before (c : Program) (len k : Nat) (s t : State) (path : walk c len k s = t)
    (rest : Returns c len t) : Returns c len s := by
  obtain ⟨m,hm⟩ := rest
  exact ⟨k+m, by rw [walk_add,path,hm]⟩
