import ControlBounds

namespace EmptyProgress
open Norito.Native.Flow Norito.Release.Bounds
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def raw : Array Nat := IMAGEWORDS
def env : Env := IMAGEENV
def base : Nat := ENTRYPC

-- MOVN X10 initializes the negative offset. Four vector stores use X11 and
-- preserve X10. ADDS sets Z, and its adjacent B.NE tests that same result.
def phase (code : Array Nat) : Option (BitVec 64 × BitVec 64) := do
  let init ← code[19]?
  let adds ← code[26]?
  guard (init &&& 0xffe0001f == 0x9280000a && adds &&& 0xffc003ff == 0xb100014a)
  guard (code.extract 20 26 == #[0x6f00e400,0x8b0a012b,0x3dbff160,0x3dbff560,0x3dbff960,0x3dbffd60])
  guard ((← decode env false base (base+216) (base+108) (← code[27]?)) == .choose (base+112) (base+84))
  guard ((← code[27]?) % 16 == 1)
  return (~~~BitVec.ofNat 64 (bits init 5 16), BitVec.ofNat 64 (bits adds 10 12))

def rounds (inc : BitVec 64) : Nat → BitVec 64 → Option Nat
  | 0,_ => none
  | fuel+1,x =>
    let y := x+inc
    if y=0 then some 1 else (rounds inc fuel y).map (·+1)

def fillCost (code : Array Nat) : Option Nat := do
  let (init,inc) ← phase code
  let n ← rounds inc 1023 init
  return 2+7*n

theorem fill : fillCost raw = some 7163 := by decide +kernel

inductive Exit | ret | failed deriving DecidableEq, Repr
def finish (code : Array Nat) (stable : Bool) : Nat → Nat → Option (Nat × Exit)
  | 0,_ => none
  | k+1,pc => do
    if pc = base+76 then
      let cost ← fillCost code
      let (n,e) ← finish code stable k (base+112)
      return (cost+n,e)
    guard (base ≤ pc && (pc-base)%4 == 0 && !(base+76 < pc && pc < base+112))
    let t ← decode env false base (base+216) pc (← code[(pc-base)/4]?)
    match t with
    | .ret => return (1,.ret)
    | .abort => return (1,.failed)
    | .go q =>
      let (n,e) ← finish code stable k q
      return (n+1,e)
    | .choose a b =>
      guard (pc == base+188 && code[46]? == some 0xeb08013f && code[47]? == some 0x540000c1)
      let (n,e) ← finish code stable k (if stable then a else b)
      return (n+1,e)
    | _ => none

-- Darwin's stable cookie contract gives the true variant. Both branches
-- include the caller's final RET or the nonreturning stack failure transfer.
theorem returns (stable : Bool) : finish raw stable 54 base =
    (if stable then some (7207,.ret) else some (7203,.failed)) := by
  cases stable <;> decide +kernel

theorem frozenWord : phase (raw.set! 26 0xb100014a) = some (~~~(65471 : BitVec 64),0) := by decide +kernel
theorem frozenLoops (n : Nat) : rounds 0 n (~~~(65471 : BitVec 64)) = none := by
  induction n with | zero => rfl | succ n ih => simpa [rounds] using ih
end EmptyProgress
#print axioms EmptyProgress.returns
