import SeedAssembler
import SeedPass

/-!
The second receipt generator reuses one 160-byte slot at SP+416.
Registers that address the stack carry offsets from SP. The immutable
table uses unslid addresses. The twelve words cached at offsets 32..127
and five temporary tariff words at 608..647 occupy disjoint regions.
Receipt stores are interpreted separately in RefillWrite.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Refill
open NiuePay.Batch Generator
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

def table : List Nat :=
  [7,1793530800000,1,7,1793530800000,1,100,200,300,500,1,1793530800001]

def literal (p : Nat) := BitVec.ofNat 64 (table[(p-0x10003ea20)/8]?.getD 0)

-- Extend the shared arithmetic instruction semantics for this frame
-- and this ADRP displacement. Pair offsets from X29 are negative.
inductive Calc where
  | op (a : Generator.Op)
  | page (d : Nat)
  | stash (v off : Nat)
  | reload (v off : Nat)
  | pairFP (v w back : Nat)
  | wordFP (r back : Nat)
  | address (d back : Nat)

def Calc.act (s : Generator.State) : Calc → Generator.State
  | .op inst => Generator.stepOp literal s inst
  | .page d => s.set d 0x10003e000
  | .stash v off =>
    {s with stk := Generator.put (Generator.put s.stk off (s.v v).1) (off+8) (s.v v).2}
  | .reload v off => {s with v := Generator.put s.v v (s.pair off)}
  | .pairFP v w back => s.stp ((s.x 29).toNat-back) (s.v v) (s.v w)
  | .wordFP r back => {s with stk := Generator.put s.stk ((s.x 29).toNat-back) (s.x r)}
  | .address d back => s.set d (s.x 29 - BitVec.ofNat 64 back)

def Calc.encode : Calc → Nat
  | .op inst => inst.encode
  | .page d =>
    let pages := (0x10003e000 - 0x100000000) / 4096
    0x90000000 + ((pages % 4) <<< 29) + ((pages / 4) <<< 5) + d
  | .stash v off => 0x3d800000 + ((off / 16) <<< 10) + (31 <<< 5) + v
  | .reload v off => Generator.Op.encode (.loadQ v 31 off)
  | .pairFP v w back =>
    0xad000000 + ((128-back/16) <<< 15) + (w <<< 10) + (29 <<< 5) + v
  | .wordFP r back => 0xf8000000 + ((512-back) <<< 12) + (29 <<< 5) + r
  | .address d back => 0xd1000000 + (back <<< 10) + (29 <<< 5) + d

def compute (ops : List Calc) (s : Generator.State) := ops.foldl Calc.act s

inductive Store where
  | hash (v off : Nat)
  | tag (r off : Nat)
  | word (r off : Nat)
  | pair (r t off : Nat)
  | quad (v off : Nat)
  | both (v w off : Nat)

def Store.encode : Store → Nat
  | .hash v off => 0x3c800000 + (off <<< 12) + (24 <<< 5) + v
  | .tag r off => 0x79000000 + ((off / 2) <<< 10) + (31 <<< 5) + r
  | .word r off => Generator.Op.encode (.save r 31 off)
  | .pair r t off => 0xa9000000 + ((off / 8) <<< 15) + (t <<< 10) + (31 <<< 5) + r
  | .quad v off => Calc.encode (.stash v off)
  | .both v w off => Generator.Op.encode (.savePair v w off)

def cache (src dst : Nat) : List Calc :=
  [.page 8, .op (.loadQ 0 8 src), .stash 0 dst]

def setup : List Calc :=
  [Generator.Op.zero true 22 0xdd1d, .keep true 22 0x4f6c 16, .keep true 22 0xf491 32,
   .keep true 22 0x2545 48, .addI 24 31 416, .mask 26 .cc, .keep true 26 0xcccd 0,
   .mask 27 .threes].map Calc.op ++
  cache 0xa50 64 ++ cache 0xa60 48 ++ cache 0xa20 112 ++ [.op (.zero false 20 1)] ++
  cache 0xa70 32 ++ [.op (.mask 19 .aa), .op (.keep true 19 0xaaab 0)] ++
  cache 0xa30 96 ++ cache 0xa40 80

def begin (s : Generator.State) (seed : Word) := compute setup ((s.set 29 752).set 21 seed)

-- The LSR #12 beginning the second draw is hoisted above the kind test.
def choose : List Generator.Op := [
  .eor true 8 21 21 12, .eor false 8 8 8 25, .eor true 8 8 8 27,
  .mul 9 8 22, .mul 9 9 26, .eor true 8 8 8 12, .cmp 9 27]

def feeOps : List Generator.Op := [
  .eor false 8 8 8 25, .eor true 8 8 8 27, .mul 9 8 22,
  .umulh 10 9 19, .shift true 10 10 1, .add 10 10 10 1, .sub 9 9 10, .addI 9 9 1,
  .eor true 8 8 8 12, .eor false 8 8 8 25, .eor true 21 8 8 27, .mul 8 21 22,
  .add 10 9 9 2, .shift false 10 10 1, .splat9 0]

def markers : List Store := [.hash 0 138, .hash 0 122]
def mark := Generator.Op.zero false 11 0x101
def tags := Store.tag 11 536
def keys := Generator.Op.restorePair 2 1 96
def account := Store.quad 1 480
def charge : List Generator.Op := [.mul 8 8 19, .mask 11 .fives, .cmp 8 11, .selectZero 8 10]
def payStores : List Store := [
  .pair 20 8 496, .word 8 512, .word 31 520, .word 9 528, .word 31 416]
def revision := Calc.reload 0 80
def assessment : List Store := [.both 2 0 432, .pair 9 8 464]

def rates : List Calc := [
  .op (.restorePair 0 1 48), .pairFP 1 0 144, .op (.zero false 9 1000), .wordFP 9 112]
def tariff : List Generator.Op := [
  .eor false 8 8 8 25, .eor true 9 8 8 27, .mul 8 9 22, .umulh 10 8 26,
  .shift true 10 10 2, .add 10 10 10 2, .sub 8 8 10]
def locate := Calc.address 10 144
def priceOps : List Generator.Op := [
  .indexed 8 10 8, .eor true 9 9 9 12, .eor false 9 9 9 25, .eor true 21 9 9 27,
  .mul 9 21 22, .mul 9 9 26, .ror 10 9 1, .mov 9 8,
  .mask 11 .nines, .keep true 11 0x1999 48, .cmp 10 11]
def full := Generator.Branch.hi 174
def nonzero := Generator.Branch.zero 8 266
def reduceOps : List Generator.Op := [
  .eor true 9 21 21 12, .eor false 9 9 9 25, .eor true 21 9 9 27,
  .mul 9 21 22, .udiv 10 9 8, .msub 9 10 8 9]
def waive := Generator.Op.sub 10 8 9
def emptyTags := Store.tag 31 536
def monthKey := Calc.reload 0 112
def monthStores : List Store := [
  .quad 0 480, .pair 20 8 496, .word 9 512, .word 10 520, .word 31 528]
def timestamp := Calc.reload 0 32
def effective : List Store := [.quad 0 416, .word 31 432]

def picked (s : Generator.State) := Generator.exec choose s
def feeStart (s : Generator.State) := Generator.exec feeOps (picked s)
def marked (s : Generator.State) := Generator.exec [mark] (feeStart s)
def loaded (s : Generator.State) := Generator.exec [keys] (marked s)
def chargedFee (s : Generator.State) := Generator.exec charge (loaded s)
def paidOut (s : Generator.State) := revision.act (chargedFee s)
def schedule (s : Generator.State) := compute rates (picked s)
def based (s : Generator.State) := locate.act (Generator.exec tariff (schedule s))
def selected (s : Generator.State) := Generator.exec priceOps (based s)
def reduced (s : Generator.State) := Generator.exec reduceOps (selected s)
def balanced (t : Generator.State) := Generator.exec [waive] t
def billed (t : Generator.State) := monthKey.act (balanced t)
def finalMonth (t : Generator.State) := timestamp.act (billed t)

end NiuePay.A64.Deferred.Capture.Projection.Refill
