import SeedMachine

/-!
Straight-line fragments in linked instruction order. The indices count
words from 0x1000037a0, after the null allocation branch. SeedImage
checks the entire re-encoding and the six read-only words.
-/
namespace NiuePay.A64.Deferred.Capture.Generator
open NiuePay.Batch ColumnMemory
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def startOps : List Op := [
  .mov 22 0, .save 19 31 80,
  .zero true 9 0xdd1d, .keep true 9 0x4f6c 16, .keep true 9 0xf491 32, .keep true 9 0x2545 48,
  .zero false 8 0x4240, .keep false 8 15 16, .addI 10 0 122,
  .zero true 3 0xcdef, .keep true 3 0x89ab 16, .keep true 3 0x4567 32, .keep true 3 0x123 48,
  .mask 11 .cc, .keep true 11 0xcccd 0, .mask 12 .threes,
  .page 13, .loadQ 0 13 0x6e0, .page 13, .loadQ 1 13 0x6f0,
  .zero false 13 1000, .addI 14 31 1008, .mask 15 .nines, .keep true 15 0x1999 48,
  .zero true 16 0x2781, .keep true 16 0x96c4 16, .keep true 16 0x1a1 32, .zero false 17 1,
  .page 0, .loadQ 2 0 0x6d0, .mask 0 .aa, .keep true 0 0xaaab 0,
  .mask 1 .fives, .splat9 3, .zero false 2 0x4240, .keep false 2 15 16]
def beginLoop : Branch := .jump 90

def draw (dest : Nat) : List Op := [
  .eor true 3 3 3 12, .eor false 3 3 3 25, .eor true 3 3 3 27, .mul dest 3 9]

def payOps : List Op := [.zero true 4 0, .zero true 20 0] ++ draw 5 ++ [
  .umulh 6 5 0, .shift true 6 6 1, .add 6 6 6 1, .sub 5 5 6, .addI 5 5 1] ++ draw 6 ++ [
  .add 7 5 5 2, .shift false 7 7 1, .mul 6 6 0, .cmp 6 1, .selectZero 7 7,
  .zero false 19 1, .addI 21 31 368, .savePair 3 3 1008, .save 19 31 688,
  .addI 23 31 880, .mov 6 7, .mov 25 5, .mov 24 7]

def joinOps : List Op := [
  .save 25 23 0, .save 24 21 0, .restore 21 176, .restore 23 688,
  .restore 24 880, .restore 25 368]

def exports : List StoreOp := [
  .word 20 122, .word 21 114, .word 23 106, .quad 2 98,
  .word 17 82, .word 24 74, .word 25 66, .quad 2 58,
  .word 17 42, .word 6 34, .word 7 26, .word 4 18, .word 5 10,
  .byte 19 2, .byte 19 1]

def reload : List Op := [.restorePair 4 5 1008]
def finish : Branch := .done 133

def pickOps : List Op := draw 4 ++ [.mul 4 4 11, .cmp 4 12]
def kind : Branch := .hi 37

def tariffOps : List Op := [.savePair 0 1 1008, .save 13 31 1040] ++ draw 4 ++ [
  .umulh 5 4 11, .shift true 5 5 2, .add 5 5 5 2, .sub 4 4 5, .indexed 6 14 4]
def waiverOps : List Op := draw 4 ++ [.mul 4 4 11, .ror 4 4 1, .mov 7 6, .cmp 4 15]
def full : Branch := .hi 124
def checkRate : Branch := .zero 6 1127
def partialOps : List Op := draw 4 ++ [.udiv 5 4 6, .msub 7 5 6 4]
def monthOps : List Op := [
  .zero true 5 0, .zero false 19 0, .zero true 24 0, .sub 4 6 7,
  .addI 21 31 688, .addI 23 31 176, .zero false 20 1, .mov 25 16]
def back : Branch := .jump 65

def table : List Nat := [7, 1793530800000, 100, 200, 300, 500]
def literal (addr : Nat) : Word :=
  BitVec.ofNat 64 (table[(addr-0x10004a6d0)/8]?.getD 0)

def start (p : Word) (s : State) := exec startOps (s.set 0 p) literal

/-- One traversal up to the pair store at index 87. An out-of-region
branch or a zero divisor cannot silently select a different path. -/
def publish (s : State) : State := exec reload (exec joinOps s)
def maintenance (s : State) : Option State :=
  let t := exec waiverOps (exec tariffOps s)
  if full.next 116 t = 124 then some (publish (exec monthOps t))
  else if checkRate.next 117 t = 118 then
    some (publish (exec monthOps (exec partialOps t)))
  else none

def traverse (s : State) : Option State :=
  let t := exec pickOps s
  if kind.next 96 t = 37 then some (publish (exec payOps t)) else maintenance t

theorem transfers (s : State) :
    beginLoop.next 36 s = 90 ∧ back.next 132 s = 65 ∧
    kind.next 96 s = (if s.ls then 97 else 37) ∧
    full.next 116 s = (if s.ls then 117 else 124) ∧
    finish.next 89 s = (if s.x 2 = 0 then 133 else 90) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms transfers
end NiuePay.A64.Deferred.Capture.Generator
