import Makoto.Crc64Fold
import Lean

/-! A64 little-endian FEAT_PMULL semantics for the 256- and 128-byte CRC64-XZ
strides, their initialization and 16-to-8-lane merge, and the final Barrett
reduction. The smaller merges and strides use this model in Crc64Residual.
The instruction words are read directly from a linked Mach-O text section. At
the cutpoint, source and destination denote valid, stable, disjoint ranges;
source and destination words can start at arbitrary byte addresses. The input
vector registers are unconstrained. We retain only results live at the loop
backedge, plus the complete memory-write footprint. -/
namespace Norito.Crc64Machine
open Makoto.Crc64 Makoto.Crc64Fold

inductive Expr where
  | reg (r : Nat)
  | src (i : Nat)
  | lit (value : Wide)
  | pmull (upper : Bool) (a b : Expr)
  | eor (a b : Expr)
deriving DecidableEq, Inhabited

def Expr.denote (v : Nat → Wide) (source : Nat → Wide) : Expr → Wide
  | .reg r => v r
  | .src i => source i
  | .lit k => k
  | .pmull high a b =>
      let half := if high then hi else lo
      clmul (half (a.denote v source)) (half (b.denote v source))
  | .eor a b => a.denote v source ^^^ b.denote v source

structure State where
  vec : Array Expr
  writes : Array (Option Expr)

-- The two layouts are fixed live-register contracts. The preceding source
-- block initializes lanes 1–15 from these addresses. Lane 0 carries the seed.
def lanes (copy : Bool) : List Nat :=
  (if copy then [1,5,3,2,16,7,6,4] else [1,6,4,2,16,7,5,3]) ++ [24,23,22,21,20,19,18,17]

def kl : Word := 0x8260adf2381ad81c
def kh : Word := 0xf31fd9271e228b79
def lowVec : Wide := kl.setWidth 128
def highVec : Wide := 0xf31fd9271e228b79f31fd9271e228b79

def start : State :=
  let regs := (List.range 32).map Expr.reg
  ⟨(regs.toArray.set! 25 (.lit lowVec)).set! 26 (.lit highVec), Array.replicate 16 none⟩

private def fld (w start bits : Nat) := (w >>> start) % (2^bits)

/-- Execute one instruction in the vector part. LDP/STP only accept offset
mode, positive offsets that keep both 16-byte accesses inside this iteration,
and the respective live pointer registers. No other instructions or memory
effects have an interpretation. -/
def vecStep (copy : Bool) (s : State) (w : Nat) : Option State := do
  let rd := fld w 0 5
  let rn := fld w 5 5
  let rm := fld w 16 5
  let op := w &&& 0xffe0fc00
  if op == 0x0ee0e000 || op == 0x4ee0e000 || op == 0x6e201c00 then
    let a := s.vec[rn]!
    let b := s.vec[rm]!
    let v := if op == 0x6e201c00 then Expr.eor a b else Expr.pmull (op == 0x4ee0e000) a b
    return {s with vec := s.vec.set! rd v}
  let kind := w &&& 0xffc00000
  if kind == 0x3dc00000 || kind == 0x3d800000 then
    let off := fld w 10 12
    guard (off < s.writes.size)
    if kind == 0x3dc00000 && rn == 10 then
      return {s with vec := s.vec.set! rd (.src off)}
    guard (kind == 0x3d800000 && rn == 11 && copy)
    return {s with writes := s.writes.set! off (some s.vec[rd]!)}
  let rt2 := fld w 10 5
  let off := fld w 15 7
  guard (off + 1 < s.writes.size)
  if kind == 0xad400000 && rn == 10 && rd != rt2 then
    return {s with vec := (s.vec.set! rd (.src off)).set! rt2 (.src (off+1))}
  if kind == 0xad000000 && rn == 11 && copy then
    return {s with writes := (s.writes.set! off (some s.vec[rd]!)).set! (off+1) (some s.vec[rt2]!)}
  none

/-- Encoding of B.cond with its signed, instruction-scaled 19-bit displacement. -/
private def bcond (pc target cond : Nat) :=
  0x54000000 + (((target + 2^19 - pc) % 2^19) <<< 5) + cond

private def addi (sub : Bool) (r imm : Nat) :=
  (if sub then 0xd1000000 else 0x91000000) + (imm <<< 10) + (r <<< 5) + r

private def cmpi (r imm : Nat) := 0xf100001f + (imm <<< 10) + (r <<< 5)

/-- Exact MOVZ/MOVK chain that materializes a 64-bit value at loop entry. -/
private def mov64 (r value : Nat) : List Nat :=
  (List.range 4).map fun i =>
    (if i == 0 then 0xd2800000 else 0xf2800000) + (i <<< 21) + (fld value (16*i) 16 <<< 5) + r

private def prologue (copy : Bool) (length : Nat) : List Nat :=
  let n := if copy then 13 else 11
  let h := if copy then 15 else 14
  let l := h + 1
  [cmpi n 256, bcond 1 length 3] ++ mov64 h kh.toNat ++ mov64 l kl.toNat ++
  [0x9e670000 + (l <<< 5) + 25, 0x4e080c00 + (h <<< 5) + 26]

private def control (copy : Bool) (length : Nat) : List Nat :=
  let n := if copy then 13 else 11
  [addi false 10 256] ++ (if copy then [addi false 11 256] else []) ++
  [addi true n 256, cmpi n 255, bcond (length-1) 12 8]

structure Live where
  ends : List Expr
  stores : List (Option Expr)
deriving DecidableEq

/-- The checked range begins with CMP/B.LO before the two constant
initializations. Feed the same checker's vector transition at each instruction
between this header and the counter/pointer updates and B.HI backedge. -/
def execute (copy : Bool) (words : List Nat) : Option Live := do
  let tail := control copy words.length
  let atTail := words.length - tail.length
  guard (words.length < 2^18 && 12 < atTail)
  guard (words.take 12 == prologue copy words.length && words.drop atTail == tail)
  let s ← ((words.drop 12).take (atTail-12)).foldlM (vecStep copy) start
  guard (s.vec[25]! == .lit lowVec && s.vec[26]! == .lit highVec)
  return ⟨(lanes copy).map (s.vec[·]!), s.writes.toList⟩

def laneExpr (r i : Nat) : Expr :=
  .eor (.eor (.src i) (.pmull false (.reg r) (.lit lowVec))) (.pmull true (.reg r) (.lit highVec))

def expected (copy : Bool) : Live :=
  ⟨(lanes copy).zipIdx.map (fun (r,i) => laneExpr r i),
   (List.range 16).map fun i => if copy then some (.src i) else none⟩

/-- Every accepted machine lane advances the serial, reflected CRC64
recurrence by 2048 zero bits and consumes its original little-endian block. -/
theorem wire_lane (r i : Nat) (v source : Nat → Wide) :
    let out := (laneExpr r i).denote v source
    laneRemainder (lo out) (hi out) =
      advance 2048 (laneRemainder (lo (v r)) (hi (v r))) ^^^ laneRemainder (lo (source i)) (hi (source i)) := by
  dsimp only
  have folded : (laneExpr r i).denote v source = fold (lo (v r)) (hi (v r)) kl kh ^^^ source i := by
    simp only [laneExpr, Expr.denote, Bool.false_eq_true, if_false, if_true]
    rw [show lo lowVec = kl by decide, show hi highVec = kh by decide]
    unfold fold
    ac_rfl
  rw [folded]
  exact fold_load_correct (w := 16) (by decide : (16,kl,kh) ∈ hardwarePairs) _ _ _

/-- The tested unsigned flags select a whole 256-byte block exactly when
one remains, and subtraction in the entered block does not wrap. -/
theorem loop_control (n : BitVec 64) (enters : 256 ≤ n.toNat) :
    (n - 256).toNat = n.toNat - 256 ∧
    (255 < (n - 256).toNat ↔ 512 ≤ n.toNat) := by
  have h : (n - 256).toNat = n.toNat - 256 :=
    BitVec.toNat_sub_of_le (show (256 : BitVec 64) ≤ n from enters)
  rw [h]
  omega

def memoryWord (s : Live) (v src old : Nat → Wide) (i : Nat) : Wide :=
  match (s.stores[i]?).join with
  | none => old i
  | some e => e.denote v src

def residue (s : Live) (v src : Nat → Wide) (i : Nat) : Option Word :=
  s.ends[i]?.map fun e =>
    let out := e.denote v src
    laneRemainder (lo out) (hi out)

/-- Bind the universal CRC and frame postconditions to the accepted opcode
trace. A storage index is one little-endian 16-byte word; indices beyond the
256-byte destination and the entire read-only path preserve the prior value. -/
def contract (copy : Bool) (words : List Nat) : Prop :=
    ∃ live, execute copy words = some live ∧
      (∀ (v src : Nat → Wide) (i r : Nat), (lanes copy)[i]? = some r →
        residue live v src i =
          some (advance 2048 (laneRemainder (lo (v r)) (hi (v r))) ^^^
            laneRemainder (lo (src i)) (hi (src i)))) ∧
      (∀ (v src dst : Nat → Wide) (i : Nat),
        memoryWord live v src dst i = if copy ∧ i < 16 then src i else dst i)

theorem artifact_contract {copy : Bool} {words : List Nat}
    (accepted : execute copy words = some (expected copy)) : contract copy words := by
  refine ⟨expected copy, accepted, ?_, ?_⟩
  · intro v src i r h
    simp [residue, expected, List.getElem?_zipIdx, h, wire_lane]
  · intro v src dst i
    by_cases hit : i < 16
    · cases copy <;> simp [memoryWord, expected, hit, Expr.denote]
    · simp [memoryWord, expected, hit]

theorem pointer_advance (p : BitVec 64) (valid : p.toNat + 256 < 2^64) :
    (p + 256).toNat = p.toNat + 256 := BitVec.toNat_add_of_lt valid

/-- The first block contains the running CRC. The 15 subsequent lane values
must be loaded from consecutive source words before entering the stride.
Encoding these transfers in terms of their specified logical order fixes
which input and result registers correspond to each serial stream position. -/
private def transfers (copy : Bool) (atWord count : Nat) : List Nat := Id.run do
  let rs := lanes copy
  let mut code := []
  for i in List.range count do
    let slot := atWord + i
    let r := rs[slot+1]!
    let off := slot <<< 10
    if copy then
      code := code ++ [0x3dc00000 + off + (10 <<< 5) + r,
                       0x3d800000 + off + (11 <<< 5) + r]
    else if i % 2 == 0 then
      if i+1 < count then
        code := code ++ [0xad400000 + (slot <<< 15) + (rs[slot+2]! <<< 10) + (10 <<< 5) + r]
      else code := code ++ [0x3dc00000 + off + (10 <<< 5) + r]
  return code

def initWords (copy : Bool) (skipSmall skipMedium : Nat) : List Nat :=
  let n := if copy then 13 else 11
  let t := if copy then 15 else 14
  let low := transfers copy 0 7
  [0xf1000000 + (112 <<< 10) + (n <<< 5) + t, bcond 1 skipSmall 3] ++ low ++
    [cmpi t 128, bcond (low.length+3) skipMedium 3] ++ transfers copy 7 8 ++
    [addi false 10 240] ++ (if copy then [addi false 11 240] else []) ++ [addi true n 240]

/-- On the path to the grouped loop, the first two B.LO checks fall through
and the remaining count still contains one whole 256-byte stride. -/
theorem init_control (n : Word) (enough : 496 ≤ n.toNat) :
    112 ≤ n.toNat ∧ 128 ≤ (n-112).toNat ∧ 256 ≤ (n-240).toNat := by
  have h112 : (n-112).toNat = n.toNat-112 :=
    BitVec.toNat_sub_of_le (show (112 : Word) ≤ n from (by omega : 112 ≤ n.toNat))
  have h240 : (n-240).toNat = n.toNat-240 :=
    BitVec.toNat_sub_of_le (show (240 : Word) ≤ n from (by omega : 240 ≤ n.toNat))
  rw [h112,h240]
  omega

def k8l : Word := 0x8757d71d4fcc1000
def k8h : Word := 0xd7d86b2af73de740
def low8 : Wide := 0x8757d71d4fcc1000
def high8 : Wide := 0xd7d86b2af73de740d7d86b2af73de740

private def initial8 (lowReg : Nat) : State :=
  let regs := ((List.range 32).map Expr.reg).toArray
  ⟨(regs.set! lowReg (.lit low8)).set! 25 (.lit high8), Array.replicate 8 none⟩

private def fmov (d x : Nat) := 0x9e670000 + (x <<< 5) + d
private def dupX (v x : Nat) := 0x4e080c00 + (x <<< 5) + v

/-- The first 42 instructions after the long backedge merge the 16 lanes
to eight. DUP is scheduled after the first PMULL, which reads the separate
low-word vector; the first instruction before DUP is checked explicitly. -/
def merge8 (copy : Bool) (words : List Nat) : Option Live := do
  let h := if copy then 16 else 15
  let l := h-1
  let intro := mov64 h k8h.toNat ++ mov64 l k8l.toNat ++ [fmov 26 l]
  guard (words.length == 42 && words.take 9 == intro)
  guard (words[9]? == some 0x0efae03b && words[10]? == some (dupX 25 h))
  let data := [0x0efae03b] ++ words.drop 11
  guard (data.all fun w => [0x0ee0e000,0x4ee0e000,0x6e201c00].contains (w &&& 0xffe0fc00))
  let s ← data.foldlM (vecStep copy) (initial8 26)
  guard (s.vec[25]! == .lit high8)
  return ⟨((lanes copy).take 8).map (s.vec[·]!), s.writes.toList⟩

def merge8Expr (r second : Nat) : Expr :=
  .eor (.reg second) (.eor (.pmull true (.reg r) (.lit high8)) (.pmull false (.reg r) (.lit low8)))

def mergeExpected (copy : Bool) : Live :=
  ⟨((lanes copy).take 8).zipWith merge8Expr ((lanes copy).drop 8), List.replicate 8 none⟩

def execute8 (copy : Bool) (skip : Nat) (words : List Nat) : Option Live := do
  let n := if copy then 13 else 11
  let l := if copy then 15 else 14
  guard (words.take 3 == [cmpi n 128, bcond 1 skip 3, fmov 17 l] && words.length ≤ skip && skip < 2^18)
  let tail := [addi false 10 128] ++ (if copy then [addi false 11 128] else []) ++
    [addi true n 128, cmpi n 127, bcond (words.length-1) 3 8]
  let atTail := words.length - tail.length
  guard (3 < atTail && words.drop atTail == tail)
  let s ← ((words.drop 3).take (atTail-3)).foldlM (vecStep copy) (initial8 17)
  guard (s.vec[17]! == .lit low8 && s.vec[25]! == .lit high8)
  return ⟨((lanes copy).take 8).map (s.vec[·]!), s.writes.toList⟩

def lane8Expr (r i : Nat) : Expr :=
  .eor (.eor (.src i) (.pmull false (.reg r) (.lit low8))) (.pmull true (.reg r) (.lit high8))

def expected8 (copy : Bool) : Live :=
  ⟨((lanes copy).take 8).zipIdx.map (fun (r,i) => lane8Expr r i),
   (List.range 8).map fun i => if copy then some (.src i) else none⟩

private theorem correct8 (a b out : Wide)
    (folded : out = fold (lo a) (hi a) k8l k8h ^^^ b) :
    laneRemainder (lo out) (hi out) =
      advance 1024 (laneRemainder (lo a) (hi a)) ^^^ laneRemainder (lo b) (hi b) := by
  subst out
  exact fold_load_correct (w := 8) (by decide : (8,k8l,k8h) ∈ hardwarePairs) _ _ _

/-- The merged lane consumes the preexisting high lane, while the residual
128-byte stride consumes the next eight original source words. -/
theorem eight_remainders (r t i : Nat) (v src : Nat → Wide) :
    let merged := (merge8Expr r t).denote v src
    let copied := (lane8Expr r i).denote v src
    laneRemainder (lo merged) (hi merged) =
      advance 1024 (laneRemainder (lo (v r)) (hi (v r))) ^^^ laneRemainder (lo (v t)) (hi (v t)) ∧
    laneRemainder (lo copied) (hi copied) =
      advance 1024 (laneRemainder (lo (v r)) (hi (v r))) ^^^ laneRemainder (lo (src i)) (hi (src i)) := by
  constructor <;> apply correct8 <;>
    simp only [merge8Expr, lane8Expr, Expr.denote, Bool.false_eq_true, if_false, if_true,
      show lo low8 = k8l by decide, show hi high8 = k8h by decide, fold] <;> ac_rfl

structure FinalState where
  x : Nat → Word
  v : Nat → Wide

private def put {α : Type} (f : Nat → α) (d : Nat) (value : α) : Nat → α :=
  fun i => if i == d then value else f i

/-- Straight-line A64 operations for Barrett reduction. Widening a 64-bit
SIMD destination clears its high half; PMULL returns a full 128-bit product. -/
def finalStep (s : FinalState) (w : Nat) : Option FinalState := do
  let rd := fld w 0 5
  let rn := fld w 5 5
  let rm := fld w 16 5
  if w &&& 0xfffffc00 == 0x9e670000 then
    return {s with v := put s.v rd ((s.x rn).setWidth 128)}
  if w &&& 0xfffffc00 == 0x9e660000 then
    return {s with x := put s.x rd (lo (s.v rn))}
  if w &&& 0xfffffc00 == 0x4e183c00 then
    return {s with x := put s.x rd (hi (s.v rn))}
  if w &&& 0xfffffc00 == 0x4e180400 then
    let h := hi (s.v rn)
    return {s with v := put s.v rd (h ++ h)}
  let op := w &&& 0xffe0fc00
  if op == 0x2e201c00 then
    return {s with v := put s.v rd ((lo (s.v rn) ^^^ lo (s.v rm)).setWidth 128)}
  if op == 0x6e201c00 then
    return {s with v := put s.v rd (s.v rn ^^^ s.v rm)}
  if op == 0x0ee0e000 then
    return {s with v := put s.v rd (clmul (lo (s.v rn)) (lo (s.v rm)))}
  if op == 0xca000000 then
    return {s with x := put s.x rd (s.x rn ^^^ s.x rm)}
  none

def finalWords (out : Nat) : List Nat :=
  [0x9e670180,0x0ee0e020,0x4e180421,0x2e201c21,0x9e670122,0x0ee2e021,
   0x9e660029,0x9e670102,0x0ee2e021,0x6e211c00,0x4e183c08,0xca090100 + out]

def finalize (words : List Nat) (s : FinalState) (out : Nat) : Option Word :=
  (words.foldlM finalStep s).map (fun post => post.x out)

private theorem lo_doubled (x : Word) : (x ++ x).setWidth 64 = x := by
  rw [BitVec.setWidth_append (x := x) (y := x)]
  simp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- For an arbitrary incoming lane and arbitrary unused registers, the twelve
decoded instructions return the serial wire residue. The continuation in the
library keeps it in x8; the benchmark supplies a running register in x0. -/
theorem final_correct {ws : List Nat} {out : Nat} (observed : ws = finalWords out)
    (location : out = 0 ∨ out = 8) (s : FinalState)
    (k : s.x 12 = foldToWord) (a : s.x 9 = reciprocal) (b : s.x 8 = reductionPolynomial) :
    finalize ws s out = some (laneRemainder (lo (s.v 1)) (hi (s.v 1))) := by
  subst ws
  rcases location with loc | loc <;> subst out <;>
    simp +decide [finalize, finalWords, List.foldlM, finalStep, fld, put, k, a, b, ← finish_correct,
      Makoto.Crc64Fold.finish, barrettLow, hi, lo, lo_doubled, BitVec.extractLsb'_xor, BitVec.xor_comm] <;> ac_rfl
/-- Constant startup materializations are also selected from the actual text. -/
def finalBaseConstants : List Nat :=
  mov64 9 reciprocal.toNat ++ mov64 8 reductionPolynomial.toNat

def finalFoldConstant : List Nat := mov64 12 foldToWord.toNat

end Norito.Crc64Machine
