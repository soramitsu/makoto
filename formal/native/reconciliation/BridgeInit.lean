import BridgeMemory
import PushResult

/-!
Interpret the first sixteen words of the bounded caller. The first
pair store decrements SP by 96. FP is computed before the second stack
adjustment. Three stores of Q0,Q0 initialize the ledger from high to
low, leaving all twelve saved register words intact. Reservation is
external and must preserve the ledger for the next phase.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Bridge.Init
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
set_option format.width 200

def saveReg (i : Nat) := if i < 10 then 28 - i else 19 + i

private def savePair (i : Nat) :=
  let op := if i = 0 then 0xa9800000 + (128 - 96/8)*32768
            else 0xa9000000 + (2*i)*32768
  op + saveReg (2*i+1)*1024 + 31*32 + saveReg (2*i)

private def move (d r : Nat) := 0xaa0003e0 + r*65536 + d
private def addSP (d n : Nat) := 0x91000000 + n*1024 + 31*32 + d
private def subSP (n : Nat) := 0xd1000000 + n*1024 + 31*32 + 31
private def pairQ0 (d : Nat) := 0xad000000 + d/16*32768 + 31*32

private def high := 192
private def middle := 160
private def low := 128

def assemble :=
  (List.range 6).map savePair ++
  [addSP 29 80,subSP 672,move 25 1,move 21 0,move 20 8,0x6f00e400,
   pairQ0 high,addSP 19 224,pairQ0 middle,pairQ0 low]

theorem matched : Boundary.Image.caller.take 16 = assemble := by decide +kernel

def sp (x : Regs) := x 31 - 96 - 672

def bank (x : Regs) : Regs := fun r => match r with
  | 29 => offset (x 31 - 96) 80
  | 31 => sp x
  | 25 => x 1
  | 21 => x 0
  | 20 => x 8
  | 19 => offset (sp x) 224
  | _ => x r

theorem registers (x : Regs) :
    bank x 31 = sp x ∧ bank x 29 = offset (sp x) 752 ∧ bank x 25 = x 1 ∧
    bank x 21 = x 0 ∧ bank x 20 = x 8 ∧ bank x 19 = columns (sp x) := by
  refine ⟨rfl,?_,rfl,rfl,rfl,rfl⟩
  change x 31 - 96 + 80 = x 31 - 96 - 672 + (672 + 80)
  rw [← BitVec.add_assoc,BitVec.sub_add_cancel]

theorem stack (x : Regs) (room : 1072 ≤ (x 31).toNat) (aligned : (x 31).toNat % 16 = 0) :
    (sp x).toNat + 768 = (x 31).toNat ∧ 304 ≤ (sp x).toNat ∧ (sp x).toNat % 16 = 0 := by
  have first : (96 : Word) ≤ x 31 := BitVec.le_def.mpr (show 96 ≤ (x 31).toNat by omega)
  have spot : (x 31 - 96).toNat = (x 31).toNat - 96 := BitVec.toNat_sub_of_le first
  have next : (672 : Word) ≤ x 31 - 96 :=
    BitVec.le_def.mpr (show 672 ≤ (x 31 - 96).toNat by omega)
  rw [sp,BitVec.toNat_sub_of_le next,spot,show (672 : Word).toNat = 672 by rfl]
  omega

variable {x : Regs} {v : Vectors} {b : Bases} {m post : Memory}

theorem layout (x : Regs) (room : 1072 ≤ (x 31).toNat) (aligned : (x 31).toNat % 16 = 0)
    (away : ∀ c, c < 8 → (allocation v b c).stop ≤ (x 31).toNat - 1072 ∨
      (x 31).toNat ≤ (b c).toNat) : Layout (sp x) v b := by
  obtain ⟨top,lo,align⟩ := stack x room aligned
  refine ⟨lo,by rw [top]; exact Nat.le_of_lt (x 31).isLt,align,?_⟩
  intro c hc
  have := away c hc
  omega

private def save (x : Regs) (m : Memory) : Nat → Memory
  | 0 => m
  | i+1 => write64 (save x m i) (offset (x 31 - 96) (8*i)) (x (saveReg i))

private def zeroPair (p : Word) (d : Nat) (m : Memory) : Memory := fun q =>
  let base := (offset p d).toNat
  if base ≤ q.toNat ∧ q.toNat < base + 32 then some 0 else m q

def start (x : Regs) (m : Memory) : Memory :=
  let clear := zeroPair (sp x)
  clear low (clear middle (clear high (save x m 12)))

private theorem cleared (l : Layout (sp x) v b) (m : Memory) (q : Word) :
    start x m q =
      if (sp x).toNat + 128 ≤ q.toNat ∧ q.toNat < (sp x).toNat + 224
      then some 0 else save x m 12 q := by
  simp only [start,zeroPair,high,middle,low,l.position (show 128 < 768 by decide),
    l.position (show 160 < 768 by decide),l.position (show 192 < 768 by decide)]
  repeat' first | split | rfl | omega

private theorem stored (l : Layout (sp x) v b) (m : Memory) (i j : Nat) (hj : j < 8)
    (n : Nat) (hi : i < n) (hn : n ≤ 12) :
    save x m n (offset (sp x) (672 + 8*i + j)) = some (lane (x (saveReg i)) j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have translate : offset (x 31 - 96) (8*n) = offset (sp x) (672 + 8*n) := by
      rw [offset,offset,BitVec.ofNat_add,← BitVec.add_assoc]
      change _ = x 31 - 96 - 672 + 672 + BitVec.ofNat 64 (8*n)
      rw [BitVec.sub_add_cancel]
    rw [save,translate,write64,l.position (by omega),l.position (by omega)]
    by_cases here : i = n
    · subst n
      rw [if_pos (by omega),← Nat.add_assoc (sp x).toNat (672 + 8*i) j,Nat.add_sub_cancel_left]
    · rw [if_neg (by omega)]
      exact ih (by omega) (by omega)

theorem saved (l : Layout (sp x) v b) (m : Memory) (i : Nat) (hi : i < 12) :
    read64 (start x m) (offset (sp x) (672 + 8*i)) = some (x (saveReg i)) := by
  apply littleEndian
  intro j hj
  have join : offset (offset (sp x) (672 + 8*i)) j = offset (sp x) (672 + 8*i + j) := by
    simp [offset,BitVec.ofNat_add,BitVec.add_assoc]
  rw [join,cleared l,l.position (by omega),if_neg (by omega)]
  exact stored l m i j hj 12 hi (by decide)

private theorem blank (i : Nat) (hi : i < 96) :
    (RecordMemory.serialize Plan.blank)[i]? = some 0 := by
  have empty (k : Nat) : RecordMemory.field Plan.blank k = 0 := by
    unfold RecordMemory.field
    split <;> rfl
  rw [RecordMemory.serialize,List.getElem?_map,List.getElem?_range hi,Option.map_some,
    RecordMemory.byteAt,empty]
  have zero : ∀ j : Fin 8, lane 0 j.val = 0 := by decide +kernel
  exact congrArg some (zero ⟨i % 8,by omega⟩)

theorem ledger (l : Layout (sp x) v b) (m : Memory) :
    RecordMemory.Represents (start x m) (record (sp x)) Plan.blank := by
  have base : (record (sp x)).toNat = (sp x).toNat + 128 := l.position (by decide)
  have room := l.fit
  have align := l.aligned
  have valid : RecordMemory.Valid (record (sp x)) := ⟨by omega,by omega⟩
  refine ⟨valid,?_⟩
  intro i hi
  rw [blank i hi,cleared l,valid.address hi,base,if_pos (by omega)]

theorem kept (l : Layout (sp x) v b)
    (same : ∀ q, (totalsArea (record (sp x))).contains q → post q = start x m q) :
    RecordMemory.Represents post (record (sp x)) Plan.blank := by
  have init := ledger l m
  refine ⟨init.toValid,?_⟩
  intro i hi
  refine (same _ ?_).trans (init.bytes i hi)
  change (record (sp x)).toNat ≤ _ ∧ _ < (record (sp x)).toNat + 96
  rw [init.toValid.address hi]
  omega

#print axioms matched
#print axioms registers
#print axioms stack
#print axioms layout
#print axioms saved
#print axioms ledger
#print axioms kept
end NiuePay.A64.Deferred.Capture.Projection.Bridge.Init
