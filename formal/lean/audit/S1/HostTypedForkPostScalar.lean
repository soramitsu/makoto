import HostTypedForkEnd

/-! A finite observation of the logical carrier. Scalar results can be
    compared by computation without deciding any formula involving a
    package specification function. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Post
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 8192


inductive Scalar where
  | unit
  | bit (b : Bool)
  | int (n : Int)
  deriving DecidableEq

def Scalar.image : Scalar → Goal.Image
  | .unit => .unit
  | .bit b => .bool b
  | .int n => .int n

def read : Goal.Image → Option Scalar
  | .node .unit [] => some .unit
  | .node (.bool b) [] => some (.bit b)
  | .node (.int n) [] => some (.int n)
  | _ => none

theorem observed {d : Goal.Image} {v : Scalar} (ok : read d = some v) : v.image = d := by
  unfold read at ok
  split at ok <;> cases ok <;> rfl

theorem imageEq {x y : Scalar} : x.image = y.image ↔ x = y := by
  constructor
  · intro h
    have inv (d : Scalar) : read d.image = some d := by cases d <;> rfl
    exact Option.some.inj ((inv x).symm.trans ((congrArg read h).trans (inv y)))
  · rintro rfl
    rfl

theorem trueImage {x : Scalar} : x.image.yes ↔ x = .bit true := imageEq (y := .bit true)

def binary (op : SpecBinOp) (q : Bool) (x y : Scalar) : Scalar :=
  let a := x.image.num
  let b := y.image.num
  match op with
  | .Add | .Sub | .Mul | .Div | .Mod => .int (Goal.numeric (Goal.intOp op) a b)
  | .Lt => .bit (decide (a < b))
  | .Le => .bit (decide (a ≤ b))
  | .Gt => .bit (decide (a > b))
  | .Ge => .bit (decide (a ≥ b))
  | .And => .bit (decide (x = .bit true ∧ y = .bit true))
  | .Or => .bit (decide (x = .bit true ∨ y = .bit true))
  | .Implies => .bit (decide (x = .bit true → y = .bit true))
  | .Iff => .bit (decide (x = .bit true ↔ y = .bit true))
  | .Eq => if q then .bit (decide (x = .bit true ↔ y = .bit true)) else .bit (decide (x = y))
  | .Ne => if q then .bit (decide (¬ (x = .bit true ↔ y = .bit true))) else .bit (decide (x ≠ y))

theorem truth {P : Prop} [Decidable P] : Goal.Image.bool (decide P) = Goal.judged P := by
  unfold Goal.judged
  congr 2

theorem imageInt (n : Int) : (Scalar.int n).image = Goal.Image.int n := rfl
theorem imageBit (v : Bool) : (Scalar.bit v).image = Goal.Image.bool v := rfl

theorem computed (op : SpecBinOp) (q : Bool) (x y : Scalar) :
    (binary op q x y).image = Goal.meanBinary op q x.image y.image := by
  cases op <;> cases q <;>
    simp only [binary,Goal.meanBinary,Goal.compared,Goal.intOp,↓reduceIte,
      Bool.false_eq_true,imageInt,imageBit,trueImage,imageEq,truth,ne_eq]

#print axioms observed
#print axioms imageEq
#print axioms trueImage
#print axioms truth
#print axioms imageInt
#print axioms imageBit
#print axioms computed
end Makoto.S1.Cooperative.Network.Typed.Fork.Post
