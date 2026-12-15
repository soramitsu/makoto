import DeferredCode
import DeferredSpec

/-!
Small-step operations for the linked deferred maintenance kernel.
Pointer tags denote disjoint objects. The input row supplies the eight
typed values at the current index. Only the distinguished live index
can address the columns. The private frame has six scratch words,
twelve ABI saves and an incoming ninth argument just above it.
-/
namespace NiuePay.A64.Deferred
open NiuePay.Batch
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

structure Test where
  prop : Prop
  dec : Decidable prop

def test (p : Prop) [d : Decidable p] : Test := ⟨p,d⟩

def Test.pick {α : Type} (p : Test) (yes no : α) : α := @ite α p.prop p.dec yes no

def Test.both (p q : Test) : Test :=
  letI := p.dec
  letI := q.dec
  test (p.prop ∧ q.prop)

def carry (a b : Word) := test (¬ a.toNat + b.toNat < 2^64)

-- The bit tag represents a zero-extended CSET, so both a TBNZ of bit
-- zero and an ADC using the saved carry have the same meaning.
inductive Value where
  | unknown
  | saved (r : Nat)
  | totals
  | desc (j : Nat)
  | data (j : Nat)
  | len (j : Nat)
  | index (i : Word)
  | word (w : Word)
  | small (v : Nat)
  | bit (p : Test)

structure CPU where
  x : Nat → Value
  stack : Nat → Value
  dst : Nat → Value
  frame : Bool
  dirty : Bool := false
  z : Option Test := none
  c : Option Test := none
  hi : Option Test := none

def field (s : Totals) : Nat → Value
  | 0 => .word s.m | 8 => .word s.sh | 16 => .word s.sl
  | 24 => .word s.ch | 32 => .word s.cl | 40 => .word s.wh
  | 48 => .word s.wl | 56 => .word s.p | 64 => .word s.qh
  | 72 => .word s.ql | 80 => .word s.ph | 88 => .word s.pl
  | _ => .unknown

private def lengthAt (n : Lengths) : Nat → Option Word
  | 0 => some n.kind | 1 => some n.scheduled | 2 => some n.collected
  | 3 => some n.waived | 4 => some n.count | 5 => some n.assessedCount
  | 6 => some n.assessedFee | 7 => some n.flags | _ => none

def cell (r : Row) (byte : Bool) (j : Nat) : Option Value :=
  match byte, j with
  | true, 0 => some (.small r.k.toNat)
  | false, 1 => some (.word r.s)
  | false, 2 => some (.word r.c)
  | false, 3 => some (.word r.w)
  | false, 4 => some (.word r.n)
  | false, 5 => some (.word r.ac)
  | false, 6 => some (.word r.af)
  | true, 7 => some (.small r.f.toNat)
  | _, _ => none

def scalar (n : Lengths) : Value → Option Word
  | .word w | .index w => some w
  | .len j => lengthAt n j
  | .small k => some (BitVec.ofNat 64 k)
  | .bit p => some (p.pick 1 0)
  | _ => none

def small : Value → Option Nat
  | .small k => some k
  | _ => none

private def set (bank : Nat → Value) (k : Nat) (v : Value) :=
  fun j => if j == k then v else bank j

private def CPU.put (s : CPU) (k : Nat) (v : Value) : CPU :=
  {s with x := set s.x k v}

private def CPU.flags (s : CPU) (z c hi : Option Test) : CPU := {s with z, c, hi}

private def CPU.read (s : CPU) (a : Nat) : Value :=
  if a == 31 then .small 0 else s.x a

private def CPU.load (s : CPU) (base off : Nat) : Option Value := do
  guard (off % 8 == 0)
  if base == 31 then
    guard s.frame
    if off == 144 then return .desc 7
    guard (off < 144)
    match s.stack off with
    | .unknown => none
    | v => return v
  else
    match s.x base with
    | .desc j =>
      if off == 0 then return .data j
      guard (off == 8)
      return .len j
    | .totals =>
      guard (off < 96)
      return s.dst off
    | _ => none

private def CPU.store (s : CPU) (base off : Nat) (val : Value) : Option CPU := do
  guard (off % 8 == 0)
  if base == 31 then
    guard (s.frame && off < 144)
    return {s with stack := set s.stack off val}
  else
    let .totals := s.x base | none
    guard (off < 96)
    return {s with dst := set s.dst off val, dirty := true}

private def cmp (s : CPU) (x y : Word) : CPU :=
  s.flags (some (test (x = y))) (some (test (y ≤ x))) (some (test (y < x)))

private def sumFlags (s : CPU) (x y : Word) : CPU :=
  s.flags (some (test (x + y = 0))) (some (carry x y)) none

/-- Unobserved flags and unsupported value widths fail closed. -/
def transfer (n : Lengths) (row : Option Row) (s : CPU) (op : Op) : Option CPU := do
  let reg := fun r => scalar n (s.read r)
  match op with
  | .subSp bytes =>
    guard (!s.frame && bytes == 144)
    return {s with frame := true}
  | .addSp bytes =>
    guard (s.frame && bytes == 144)
    return {s with frame := false}
  | .stp a b base off =>
    let t ← s.store base off (s.read a)
    t.store base (off+8) (s.read b)
  | .str a base off => s.store base off (s.read a)
  | .ldr d base off => return s.put d (← s.load base off)
  | .ldp a b base off =>
    let x ← s.load base off
    let y ← s.load base (off+8)
    return (s.put a x).put b y
  | .indexed byte d base idx =>
    let .index _ := s.x idx | none
    let .data j := s.x base | none
    return s.put d (← cell (← row) byte j)
  | .mov d a => return s.put d (s.read a)
  | .imm _ d k => return s.put d (.small k)
  | .lsr d a k => return s.put d (.word ((← reg a) >>> k))
  | .mvn d a => return s.put d (.word (BitVec.not (← reg a)))
  | .neg d a => return s.put d (.word (-(← reg a)))
  | .andImm d a mask =>
    let x ← small (s.read a)
    guard (mask == 7 || mask == 15)
    return s.put d (.small (x % (mask+1)))
  | .add d a b => return s.put d (.word ((← reg a) + (← reg b)))
  | .sub d a b => return s.put d (.word ((← reg a) - (← reg b)))
  | .addImm d a k => return s.put d (.word ((← reg a) + BitVec.ofNat 64 k))
  | .subImm d a k => return s.put d (.word ((← reg a) - BitVec.ofNat 64 k))
  | .adds d a b =>
    let x ← reg a
    let y ← reg b
    return (sumFlags s x y).put d (.word (x+y))
  | .subs d a b =>
    let x ← reg a
    let y ← reg b
    return (cmp s x y).put d (.word (x-y))
  | .adc d a b =>
    let p ← s.c
    return s.put d (.word ((← reg a) + (← reg b) + p.pick 1 0))
  | .adcs d a b =>
    guard (b == 31)
    let p ← s.c
    let x ← reg a
    -- x + XZR + C carries exactly when C is set and x is all ones.
    let next := p.both (test (x = top))
    return (s.flags none (some next) none).put d (.word (x + p.pick 1 0))
  | .cmp a b => return cmp s (← reg a) (← reg b)
  | .cmpImm a k => return s.flags (some (test ((← small (s.read a)) = k))) none none
  | .cmn a b => return sumFlags s (← reg a) (← reg b)
  | .cmnImm a k => return sumFlags s (← reg a) (BitVec.ofNat 64 k)
  | .ccmpHs a b =>
    let p ← s.c
    return s.flags (some (p.both (test ((← reg a) = (← reg b))))) none none
  | .ccmpEqImm a k =>
    let p ← s.z
    return s.flags (some (p.both (test ((← small (s.read a)) = k)))) none none
  | .cset d .hs => return s.put d (.bit (← s.c))
  | .cinc d a .hs =>
    let p ← s.c
    return s.put d (.word ((← reg a) + p.pick 1 0))
  | .cinc d a .eq =>
    let p ← s.z
    let x ← small (s.read a)
    return s.put d (.small (p.pick (x+1) x))
  | .csinc d a b .eq =>
    let p ← s.z
    let x ← small (s.read a)
    guard (b == 31)
    return s.put d (.small (p.pick x 1))
  | .tst a 1 =>
    let .bit p := s.read a | none
    return s.flags (some (test (p.pick (1 : Word) 0 = 0))) none none
  | .csel d a b .ne =>
    let p ← s.z
    let x ← small (s.read a)
    let y ← small (s.read b)
    return s.put d (.small (p.pick y x))
  | _ => none

end NiuePay.A64.Deferred

