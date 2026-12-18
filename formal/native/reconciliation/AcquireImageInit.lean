import AcquireImage
import AcquireSlots

/-!
Decode words 6 through 20 of scratch without assuming the values
in X8 or X9 on entry. Expand each stack STP into two ordered stores.
Some pairs cross header boundaries. Match the whole list of stores
before relating the resulting byte memory to eight empty slots.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Acquire.Image
open NiuePay.Batch ColumnMemory
set_option maxRecDepth 16384
set_option maxHeartbeats 1900000
set_option format.width 200

private structure Setup where
  x8 : Option Nat := none
  x9 : Option Nat := none
  workspace : Bool := false
  writes : List (Nat × Nat) := []

private def source (s : Setup) : Nat → Option Nat
  | 8 => s.x8
  | 9 => s.x9
  | 31 => some 0
  | _ => none

-- MOVZ W8/W9, SUB X20,FP,#72 and nonnegative STP X,X,[SP,#imm].
-- The independent SUB has no effect on either store operand.
private def step (s : Setup) (w : Nat) : Option Setup := do
  if w / 2^21 = 0x52800000 / 2^21 then
    let imm := w / 32 % 65536
    match w % 32 with
    | 8 => some { s with x8 := some imm }
    | 9 => some { s with x9 := some imm }
    | _ => none
  else if w = 0xd1000000 + 72*1024 + 29*32 + 20 then
    some { s with workspace := true }
  else if w / 2^21 = 0xa9000000 / 2^21 ∧ w / 32 % 32 = 31 then
    let a ← source s (w % 32)
    let b ← source s (w / 1024 % 32)
    let d := w / 32768 % 64 * 8
    some { s with writes := s.writes ++ [(d,a),(d+8,b)] }
  else none

def decode (words : List Nat) : Option (List (Nat × Nat)) := do
  let state ← words.foldlM step ({} : Setup)
  if state.workspace then some state.writes else none

def plan : Nat → List (Nat × Nat)
  | 0 => []
  | c+1 => plan c ++ [(8+24*c,0),(8+(24*c+8),width c),(8+(24*c+16),0)]

theorem schedule : decode ((scratchWords.drop 6).take 15) = some (plan 8) := by decide +kernel

private def applyWord (sp : Word) (m : Memory) (op : Nat × Nat) :=
  store m sp op.1 (BitVec.ofNat 64 op.2)

def setupMemory (code : List Nat) (sp : Word) (m : Memory) : Option Memory := do
  let writes ← decode code
  return writes.foldl (applyWord sp) m

private theorem relative (m : Memory) (sp : Word) (d : Nat) (w : Word) :
    store m sp (8+d) w = store m (offset sp 8) d w := by
  simp [store,offset,BitVec.ofNat_add,BitVec.add_assoc]

theorem stored (m : Memory) (sp : Word) (k : Nat) :
    (plan k).foldl (applyWord sp) m = init m (offset sp 8) k := by
  induction k with
  | zero => rfl
  | succ c ih =>
    rw [plan,List.foldl_append,ih,init,commit]
    simp only [List.foldl_cons,List.foldl_nil,applyWord,relative]
    rfl

theorem initialized (m : Memory) (sp : Word) :
    setupMemory ((scratchWords.drop 6).take 15) sp m = some (init m (offset sp 8) 8) := by
  rw [setupMemory,schedule]
  exact congrArg some (stored m sp 8)

theorem grid (m : Memory) (sp : Word) (n : Nat) (b : Bases)
    (fit : sp.toNat + 200 ≤ 2^64) :
    ∃ z, setupMemory ((scratchWords.drop 6).take 15) sp m = some z ∧
      Grid z (offset sp 8) n 0 b := by
  refine ⟨_,initialized m sp,fresh ?_ m n b⟩
  rw [addr (by omega)]
  omega

#print axioms schedule
#print axioms stored
#print axioms initialized
#print axioms grid
end NiuePay.A64.Deferred.Capture.Projection.Acquire.Image
