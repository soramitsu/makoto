import SeedRemainder

/-!
Operand semantics for the 133-word ARM64 receipt generator. Stack
pointers are offsets in a separate, aligned scratch area. x10 and x22
hold actual receipt addresses. Scratch values are 64-bit words and
vectors are pairs in little-endian memory order. Only the unsigned
comparison condition and countdown result are live between operations.
-/
namespace NiuePay.A64.Deferred.Capture.Generator
open NiuePay.Batch
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

abbrev Bank := Nat → Word
abbrev Pair := Word × Word

structure State where
  x : Bank
  v : Nat → Pair
  stk : Bank
  ls : Bool

def put {α : Type} (f : Nat → α) (i : Nat) (a : α) : Nat → α :=
  fun j => if j = i then a else f j

def State.set (s : State) (d : Nat) (a : Word) := {s with x := put s.x d a}

def State.addr (s : State) (n off : Nat) :=
  if n = 31 then off else (s.x n).toNat + off

def State.pair (s : State) (off : Nat) : Pair := (s.stk off, s.stk (off+8))

def State.stp (s : State) (off : Nat) (a b : Pair) : State :=
  {s with stk := put (put (put (put s.stk off a.1) (off+8) a.2) (off+16) b.1) (off+24) b.2}

inductive Mask where
  | cc | threes | nines | aa | fives

def Mask.value : Mask → Word
  | .cc => 0xcccccccccccccccc
  | .threes => 0x3333333333333333
  | .nines => 0x9999999999999999
  | .aa => 0xaaaaaaaaaaaaaaaa
  | .fives => 0x5555555555555555

inductive Op where
  | mov (d n : Nat)
  | zero (wide : Bool) (d imm : Nat)
  | keep (wide : Bool) (d imm shift : Nat)
  | mask (d : Nat) (m : Mask)
  | addI (d n imm : Nat)
  | page (d : Nat)
  | loadQ (d n off : Nat)
  | splat9 (d : Nat)
  | save (d n off : Nat)
  | restore (d off : Nat)
  | savePair (d e off : Nat)
  | restorePair (d e off : Nat)
  | indexed (d n m : Nat)
  | eor (right : Bool) (d n m k : Nat)
  | mul (d n m : Nat)
  | umulh (d n m : Nat)
  | shift (right : Bool) (d n k : Nat)
  | add (d n m k : Nat)
  | sub (d n m : Nat)
  | cmp (n m : Nat)
  | selectZero (d m : Nat)
  | ror (d n k : Nat)
  | udiv (d n m : Nat)
  | msub (d n m a : Nat)

def stepOp (rom : Bank) (s : State) : Op → State
  | .mov d n => s.set d (s.x n)
  | .zero _ d imm => s.set d (BitVec.ofNat 64 imm)
  | .keep w d imm k =>
    let x := (s.x d &&& ~~~((65535 : Word) <<< k)) ||| (BitVec.ofNat 64 imm <<< k)
    s.set d (if w then x else x &&& 0xffffffff)
  | .mask d m => s.set d m.value
  | .addI d n k => s.set d (BitVec.ofNat 64 (s.addr n k))
  | .page d => s.set d 0x10004a000
  | .loadQ d n off =>
    let p := s.addr n off
    {s with v := put s.v d (rom p, rom (p+8))}
  | .splat9 d => {s with v := put s.v d (0x0909090909090909, 0x0909090909090909)}
  | .save d n off => {s with stk := put s.stk (s.addr n off) (s.x d)}
  | .restore d off => s.set d (s.stk off)
  | .savePair d e off => s.stp off (s.v d) (s.v e)
  | .restorePair d e off => {s with v := put (put s.v d (s.pair off)) e (s.pair (off+16))}
  | .indexed d n m => s.set d (s.stk ((s.x n).toNat + 8*(s.x m).toNat))
  | .eor right d n m k => s.set d (s.x n ^^^ (if right then s.x m >>> k else s.x m <<< k))
  | .mul d n m => s.set d (s.x n * s.x m)
  | .umulh d n m => s.set d (high (s.x n) (s.x m))
  | .shift right d n k => s.set d (if right then s.x n >>> k else s.x n <<< k)
  | .add d n m k => s.set d (s.x n + (s.x m <<< k))
  | .sub d n m => s.set d (s.x n - s.x m)
  | .cmp n m => {s with ls := decide (s.x n ≤ s.x m)}
  | .selectZero d m => s.set d (if s.ls then 0 else s.x m)
  | .ror d n k => s.set d ((s.x n).rotateRight k)
  | .udiv d n m => s.set d (s.x n / s.x m)
  | .msub d n m a => s.set d (s.x a - s.x n * s.x m)

def exec (ops : List Op) (s : State) (rom : Bank := fun _ => 0) :=
  ops.foldl (stepOp rom) s

inductive Branch where
  | jump (target : Nat)
  | hi (target : Nat)
  | zero (reg target : Nat)
  | done (target : Nat)

def Branch.next (pc : Nat) (s : State) : Branch → Nat
  | .jump target => target
  | .hi target => if s.ls then pc+1 else target
  | .zero r target => if s.x r = 0 then target else pc+1
  | .done target => if s.x 2 = 0 then target else pc+1

-- The signed STUR displacements are represented by their magnitudes.
inductive StoreOp where
  | word (d disp : Nat)
  | quad (d disp : Nat)
  | byte (d disp : Nat)

def StoreOp.start : StoreOp → Nat
  | .word _ k | .quad _ k | .byte _ k => 122-k

def StoreOp.width : StoreOp → Nat
  | .word .. => 8
  | .quad .. => 16
  | .byte .. => 1

def StoreOp.value (s : State) (i : Nat) : StoreOp → Word
  | .word d _ | .byte d _ => s.x d
  | .quad d _ => if i < 8 then (s.v d).1 else (s.v d).2

end NiuePay.A64.Deferred.Capture.Generator
