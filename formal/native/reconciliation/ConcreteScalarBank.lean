import ConcreteScalarWords

/- Port names model User mode and EL0.  The R-bank aliases the low halves of
   the X-bank.  Register 31 as a zero register is distinct from SP_EL0. -/
namespace NiuePay.ConcreteScalar

inductive Flag where
  | n | z | c | v | q | ge
  deriving DecidableEq

def Flag.width (f : Flag) := if f = .ge then 4 else 1

inductive Port where
  | gpr (i : Nat)
  | pc | sp
  | flag (f : Flag)

def Port.width : Port → Nat
  | .flag f => f.width
  | _ => 64

inductive Dest where
  | r (i : Nat)
  | x (i w : Nat)
  | sp
  | flag (f : Flag)

abbrev SailBank := (p : Port) → BitVec p.width
abbrev CBank := Port → Nat

def lower (b : SailBank) : CBank := fun p => (b p).toNat

def updateVec (b : SailBank) (d : Dest) (v : Int) : SailBank := fun p =>
  match p with
  | .gpr j =>
    match d with
    | .r i =>
      if i = j then (b (.gpr j)).extractLsb' 32 32 ++ BitVec.ofInt 32 v
      else b (.gpr j)
    | .x i w =>
      if i = j ∧ i ≠ 31 then (BitVec.ofInt w v).setWidth 64
      else b (.gpr j)
    | _ => b (.gpr j)
  | .pc => b .pc
  | .sp => match d with
    | .sp => BitVec.ofInt 64 v
    | _ => b .sp
  | .flag f =>
    match d with
    | .flag g => if f = g then BitVec.ofInt f.width v else b (.flag f)
    | _ => b (.flag f)

def updateInt (b : CBank) (d : Dest) (v : Int) : CBank := fun p =>
  match d, p with
  | .r i, .gpr j => if i = j then
      (((b p >>> 32) % 2^32) <<< 32) ||| residue 32 v else b p
  | .x i w, .gpr j => if i = 31 then b p
      else if i = j then residue w v % 2^64 else b p
  | .sp, .sp => residue 64 v
  | .flag f, .flag g => if g = f then residue g.width v else b p
  | _, _ => b p

theorem updateAgreement (b : SailBank) (d : Dest) (v : Int) :
    lower (updateVec b d v) = updateInt (lower b) d v := by
  funext p
  cases p <;> cases d <;>
    simp only [lower, updateVec, updateInt, residue] <;>
    (repeat' split) <;> try rfl
  · grind
  · exact BitVec.toNat_setWidth 64 (BitVec.ofInt _ _)
  all_goals grind

theorem preservedUpper (b : SailBank) (i : Nat) (v : Int) :
    (updateVec b (.r i) v (.gpr i)).extractLsb' 32 32 =
    (b (.gpr i)).extractLsb' 32 32 := by
  let x : BitVec 64 := b (.gpr i)
  have h (y : BitVec 64) (z : BitVec 32) :
      (y.extractLsb' 32 32 ++ z).extractLsb' 32 32 = y.extractLsb' 32 32 := by
    bv_decide
  simp only [updateVec, if_true]
  exact h x _

theorem discard31 (b : CBank) (w : Nat) (v : Int) : updateInt b (.x 31 w) v = b := by
  funext p
  cases p <;> simp [updateInt]

#print axioms updateAgreement
#print axioms preservedUpper
#print axioms discard31
end NiuePay.ConcreteScalar
