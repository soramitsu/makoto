import ExecutionHelpers
import ExecutionWritesRows

/-! Interpret the four immediate and carry replies in the write traces.
Each pair of replies comes from a single expansion of a 12-bit input
and PSTATE.C. The trace indices are those of the pinned write inventory. -/
namespace NiuePay.ExecutionCarry
open ExecutionOperands ExecutionWrites
open ExecutionHelpers (Pattern assemble assembled_eq fits_wire)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

structure Cell where
  imm : Pattern
  carry : Pattern
  wordWidth : imm.length = 32
  bitWidth : carry.length = 1

structure Bank where
  rows : Bool → Bool → List Cell
  size : ∀ t ci, (rows t ci).length = 32

def index (compiled : Bool) (x : Nat) :=
  (if compiled then x >>> 7 else x / 128) % 32

theorem index_eq (x : Nat) : index true x = index false x := by
  simp [index,Nat.shiftRight_eq_div_pow]

def pick (compiled : Bool) (b : Bank) (t ci : Bool) (x : Nat) : Cell :=
  (b.rows t ci)[index compiled x]'(by
    rw [b.size]
    exact Nat.mod_lt _ (by decide))

def pair (compiled : Bool) (b : Bank) (t ci : Bool) (x : Nat) : Nat × Nat :=
  let cell := pick compiled b t ci x
  (assemble compiled x cell.imm, assemble compiled x cell.carry)

theorem values (a b : Bank) (same : b = a) : pair true b = pair false a := by
  subst b
  funext t ci x
  have h : pick true a t ci x = pick false a t ci x := by simp only [pick,index_eq]
  simp only [pair,h,assembled_eq]

theorem widths (a : Bank) (t ci : Bool) (x : Nat) :
    (pair false a t ci x).1 < 2^32 ∧ (pair false a t ci x).2 < 2 := by
  let cell := pick false a t ci x
  have w := fits_wire x cell.imm
  have b := fits_wire x cell.carry
  rw [cell.wordWidth] at w
  rw [cell.bitWidth] at b
  exact ⟨w,b⟩

def payload (word : Nat) (t : Bool) : Nat :=
  let s : Frame := ⟨word,false,fun _ _ => 0⟩
  (eval s false (if t then e224 else e216)).toNat

private theorem joined (l r : Int) (m w : Nat) (small : l.toNat < 2^m) :
    (ExecutionWrites.append false w l r).toNat < 2^(m+w) := by
  simp only [ExecutionWrites.append,Bool.false_eq_true,↓reduceIte,Int.toNat_natCast,
    BitVec.toNat_append,BitVec.toNat_ofNat]
  apply Nat.or_lt_two_pow
  · rw [Nat.shiftLeft_eq,Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt (Nat.mod_le _ _) small)
      (Nat.two_pow_pos _)
  · exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) (by omega))

theorem bounded (word : Nat) (t : Bool) : payload word t < 4096 := by
  let s : Frame := ⟨word,false,fun _ _ => 0⟩
  cases t
  · exact (slice ⟨0,12,by decide,by decide⟩ word).isLt
  · have top : (eval s false e221).toNat < 2^1 :=
      (slice ⟨26,1,by decide,by decide⟩ word).isLt
    have four : (eval s false e222).toNat < 2^4 :=
      joined _ (eval s false e211) 1 3 top
    exact joined _ (eval s false e223) 4 8 four

theorem direct (word : Nat) (t : Bool) :
    index false (payload word t) = payload word t / 128 := by
  have h := bounded word t
  exact Nat.mod_eq_of_lt (show payload word t / 128 < 32 by omega)

abbrev Circuit := Bool → Bool → Nat → Nat × Nat

def reply (f : Circuit) (ci : Bool) : String → List Int → Int
  | "carry", [] => ci.toNat
  | "first_a32_carry", [v,k] => (f false (test k) v.toNat).1
  | "first_t32_carry", [v,k] => (f true (test k) v.toNat).1
  | "second_a32_carry", [v,k] => (f false (test k) v.toNat).2
  | "second_t32_carry", [v,k] => (f true (test k) v.toNat).2
  | _, _ => -1

def trace (thumb second : Bool) : Trace :=
  if thumb then (if second then t29 else t30)
  else (if second then t27 else t28)

def supplied (f : Circuit) (t second ci passed : Bool) (word : Nat) :
    Option (Nat × Argument Unit) :=
  let r := f t ci (payload word t)
  if passed then some (1,if second then .word 1 r.2 else .word 32 r.1) else none

theorem selected_pair (f : Circuit) (t second ci passed : Bool) (word : Nat) :
    observe ⟨word,passed,reply f ci⟩ false (trace t second) =
    supplied f t second ci passed word := by
  cases passed <;> cases t <;> cases second <;> cases ci <;> rfl

/-- Neither source initializer can influence the paired transfer. -/
theorem overridden (f : Circuit) (t second ci passed : Bool) (word : Nat) (before : Expr) :
    observe ⟨word,passed,reply f ci⟩ false
      { trace t second with start := .plain before } =
    supplied f t second ci passed word := by
  cases passed <;> cases t <;> cases second <;> cases ci <;> rfl

theorem entry (a b : Bank) (same : b = a) (t second ci passed : Bool) (word : Nat) :
    observe ⟨word,passed,reply (pair true b) ci⟩ true (trace t second) =
      supplied (pair false a) t second ci passed word ∧
    observe ⟨word,passed,reply (pair false a) ci⟩ false (trace t second) =
      supplied (pair false a) t second ci passed word := by
  rw [values a b same,ExecutionWrites.equal,selected_pair]
  exact ⟨rfl,rfl⟩

#print axioms index_eq
#print axioms values
#print axioms widths
#print axioms bounded
#print axioms direct
#print axioms selected_pair
#print axioms overridden
#print axioms entry
end NiuePay.ExecutionCarry
