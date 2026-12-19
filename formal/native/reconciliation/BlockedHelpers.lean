import BlockedWords
import BlockedVSet

/-! Decode the bytes projected from the timed links. The scalar selector
uses EXT at a byte offset of 15, including reads that alias Rd. The
semantics are transcribed from Arm v9.4-a instrs64.sail clause 205 with
AdvSIMD enabled. All source values come from the incoming register file. -/
namespace NiuePay.BlockedHelpers
open BlockedWords BlockedVSet
set_option autoImplicit false
set_option maxHeartbeats 2000000

def fetch : Site → Nat × W
  | (pc, a, b, c, d) => (pc, d ++ c ++ b ++ a)

theorem fetched : batch.map fetch = pins := by decide

theorem batchDecoded :
    (batch.map fetch).map (fun p => (p.1, decode p.2)) =
    [(258,some (.bsl 25 2 1)), (260,some (.bsl 19 4 3)),
     (271,some (.umaxv 6 6 64)), (273,some (.umaxv 6 24 128)),
     (278,some (.uaddlv 5 5))] := by
  rw [fetched, decoded]

abbrev Operands := Nat × Nat × Nat

/-- Admit just Q=1, imm4=15. Retain both source indices in encoded order. -/
def decodeExt (w : W) : Option Operands :=
  if w &&& 0xffe0fc00#32 = 0x6e007800#32 then
    some ((w.extractLsb' 0 5).toNat, (w.extractLsb' 5 5).toNat, (w.extractLsb' 16 5).toNat)
  else none

def expected : List (Nat × Operands) :=
  [(352,0,0,1), (354,19,1,18), (387,18,18,19), (388,26,19,11),
   (438,11,11,10), (460,10,10,15), (506,1,15,30), (528,30,30,3),
   (574,1,3,11), (596,3,11,2), (642,1,2,11), (668,26,11,3),
   (722,1,3,10), (761,4,10,7), (816,3,7,1), (819,1,1,5)]

theorem extDecoded :
    (scalar.map fetch).map (fun p => (p.1, decodeExt p.2)) =
    expected.map (fun p => (p.1, some p.2)) := by decide

def extract15 (vl : Nat) (lo hi : Q) : Q := vSet vl ((hi ++ lo).extractLsb' 120 128)

theorem extShift {vl : Nat} (h : 128 ≤ vl) (lo hi : Q) :
    extract15 vl lo hi = (lo >>> 120) ||| (hi <<< 8) := by
  rw [extract15, qWrite h, BitVec.setWidth_eq, BitVec.eq_of_getLsbD_eq_iff]
  intro i lt
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_or,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases first : i < 8
  · simp [lt, first, show 120+i < 128 by omega]
  · have large : 128 ≤ 120+i := by omega
    simp [lt, first, Nat.not_lt.mpr large, BitVec.getLsbD_of_ge lo _ large,
          show 120+i-128 = i-8 by omega]

theorem extBytes {vl : Nat} (h : 128 ≤ vl) (lo hi : Q) (j : Nat) (hj : j < 16) :
    (extract15 vl lo hi).extractLsb' (8*j) 8 =
      if j = 0 then lo.extractLsb' 120 8 else hi.extractLsb' (8*(j-1)) 8 := by
  rw [extract15, qWrite h, BitVec.setWidth_eq, BitVec.eq_of_getLsbD_eq_iff]
  intro i lt
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  by_cases first : j = 0
  · subst j
    simp [lt, show i < 128 by omega, show 120+i < 128 by omega]
  · simp [first, lt, show 8*j+i < 128 by omega, show ¬ 120+(8*j+i) < 128 by omega,
          show 120+(8*j+i)-128 = 8*(j-1)+i by omega]

theorem extEffects {vl : Nat} (h : 128 ≤ vl) (q : Registers) :
    ((scalar.map fetch).map (fun p => (p.1, decodeExt p.2))).map
      (fun p => (p.1, p.2.map (fun (d,n,m) => (d, extract15 vl (q n) (q m))))) =
    expected.map (fun (pc,d,n,m) => (pc, some (d, (q n >>> 120) ||| (q m <<< 8)))) := by
  rw [extDecoded, List.map_map]
  apply List.map_congr_left
  rintro ⟨pc,d,n,m⟩ _
  simp [extShift h]

#print axioms fetched
#print axioms batchDecoded
#print axioms extDecoded
#print axioms extShift
#print axioms extBytes
#print axioms extEffects
end NiuePay.BlockedHelpers
