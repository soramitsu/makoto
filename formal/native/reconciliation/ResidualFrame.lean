import ResidualFrameCode

/-!
Project the frame and pointer instructions omitted by the scalar path
translation. Byte offsets are relative to the bottom of the 544-byte
frame. Only double-word slots are used. The stack need not be zeroed.
Assume an aligned, nonwrapping private frame and valid slice descriptors
disjoint from it. The interior may overwrite the local 384 bytes, every
volatile register and even all the saved registers in the register file.
-/
namespace NiuePay.A64.Residual.Frame
open NiuePay.Batch
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

abbrev Words := Nat → Word

structure CPU where
  x : Words
  d : Words
  mem : Words
  sp : Nat

def set (b : Words) (i : Nat) (v : Word) : Words := fun j => if i = j then v else b j

def pair (b : Words) (i j : Nat) (x y : Word) := set (set b i x) j y

def put (s : CPU) (i : Nat) (v : Word) := {s with x := set s.x i v}

-- The only writeback forms are predecrement when saving the first pair
-- and postincrement when restoring the last. Restrict all other pairs
-- to nonnegative, aligned offsets and keep both words inside the frame.
def transfer (s : CPU) (w : Nat) : Option CPU := do
  let a := w % 32
  let b := w / 1024 % 32
  let op := w &&& 0xffc003e0
  let imm := w / 32768 % 128
  let pre := op == 0x6d8003e0
  let post := op == 0x6cc003e0
  let fp := w / 16777216 == 0x6d || w / 16777216 == 0x6c
  let load := w / 4194304 % 2 == 1
  guard (a ≠ b ∧ (fp ∨ (a < 31 ∧ b < 31)))
  guard (pre ∨ post ∨ op = 0x6d0003e0 ∨ op = 0x6d4003e0 ∨
    op = 0xa90003e0 ∨ op = 0xa94003e0)
  let bytes := if pre then (128 - imm) * 8 else imm * 8
  guard (if pre then 64 ≤ imm ∧ bytes ≤ s.sp else imm < 64)
  let sp := if pre then s.sp - bytes else s.sp
  let p := if pre || post then sp else sp + bytes
  guard (384 ≤ p ∧ p + 16 ≤ 544)
  let bank := if fp then s.d else s.x
  if load then
    let next := pair bank a b (s.mem p) (s.mem (p + 8))
    let final := if post then sp + bytes else sp
    guard (final ≤ 544)
    if fp then return {s with d := next, sp := final}
    else return {s with x := next, sp := final}
  return {s with mem := pair s.mem p (p + 8) (bank a) (bank b), sp := sp}

def step (load : Word → Word) (s : CPU) (w : Nat) : Option CPU := do
  let a := w / 32 % 32
  let d := w % 32
  let imm := w / 1024 % 4096
  if w &&& 0xffe0ffe0 = 0xaa0003e0 then
    guard (d < 31 ∧ w / 65536 % 32 < 31)
    return put s d (s.x (w / 65536 % 32))
  if w &&& 0xffc003ff = 0xd10003ff then
    guard (imm ≤ s.sp ∧ imm % 16 = 0)
    return {s with sp := s.sp - imm}
  if w &&& 0xffc003ff = 0x910003ff then
    guard (s.sp + imm ≤ 544 ∧ imm % 16 = 0)
    return {s with sp := s.sp + imm}
  if w &&& 0xffc00000 = 0xf9400000 then
    guard (d < 31)
    if a = 31 then
      guard (s.sp + imm * 8 = 544)
      return put s d (s.mem 544)
    guard (imm = 0)
    return put s d (load (s.x a))
  transfer s w

def block (load : Word → Word) : List Nat → CPU → Option CPU
  | [], s => some s
  | w :: ws, s => (step load s w).bind (block load ws)

def initial (x d mem : Words) : CPU := ⟨x,d,mem,544⟩

-- X9 receives X1 before the shape branches overwrite W1. Scalar
-- operations in the intervening blocks leave these pointer sources alone.
def prologue (load : Word → Word) (x d mem : Words) : Option CPU := do
  let s ← block load keep (initial x d mem)
  block load saves s

def addresses (load : Word → Word) (x d mem : Words) := do
  let s ← prologue load x d mem
  let t ← block load pointers s
  return [t.x 13, t.x 20, t.x 21, t.x 22, t.x 23, t.x 24, t.x 5, t.x 7]

theorem setup (load : Word → Word) (x d mem : Words) :
    (prologue load x d mem).map (fun t => (t.sp, t.x 11)) = some (0, mem 544) := by
  rfl

theorem columns (load : Word → Word) (x d mem : Words) :
    addresses load x d mem =
      some [load (x 1), load (x 2), load (x 3), load (x 4),
        load (x 5), load (x 6), load (x 7), load (mem 544)] := by
  rfl

def saved (x d : Words) :=
  [x 19, x 20, x 21, x 22, x 23, x 24, x 25, x 26, x 27, x 28, x 29, x 30,
   d 8, d 9, d 10, d 11, d 12, d 13, d 14, d 15]

def finish (s : CPU) : Option (Nat × Word × Word × Word × List Word) := do
  guard (ret == [0xd65f03c0])
  return (s.sp, s.x 30, s.x 0, s.x 1, saved s.x s.d)

def framed (load : Word → Word) (x d mem work vector localMem : Words) := do
  let s ← prologue load x d mem
  let interior : CPU := ⟨work, vector, fun j => if j < 384 then localMem j else s.mem j, s.sp⟩
  finish (← block load restore interior)

theorem restored (load : Word → Word) (x d mem work vector localMem : Words) :
    framed load x d mem work vector localMem =
      some (544, x 30, work 8, work 1, saved x d) := by
  rfl

def early (load : Word → Word) (x d mem : Words) := do
  finish (← block load (restore.drop 11) (initial x d mem))

theorem frameless (load : Word → Word) (x d mem : Words) :
    early load x d mem = some (544, x 30, x 8, x 1, saved x d) := by
  rfl

#print axioms setup
#print axioms columns
#print axioms restored
#print axioms frameless
end NiuePay.A64.Residual.Frame
