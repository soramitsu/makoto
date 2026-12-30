import HostTypedSpecCarrier

/-! Compare the untyped Core operations with strict operations on
    concrete integers, booleans and integer lists. The checker refuses
    ill-sorted operands before either integer projection can default. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {m : Meaning} {r : Table} {t : Schema.Ty}
  {v : Value} {d : Image} {w : IntTy} {i j : Nat} {e a b : Spec} {view : View}
variable {x y : Image} {op : SpecBinOp} {u z : Schema.Ty}

def integral : Schema.Ty → Bool
  | .Int _ | .MathInt => true
  | _ => false

theorem intOf (ty : integral t = true) (rep : Rep p t d) : ∃ n, d = .int n := by
  cases t <;> first | contradiction | exact rep

theorem integer (ty : integral t = true) (n : Int) : Rep p t (.int n) := by
  cases t <;> first | contradiction | exact ⟨n,rfl⟩

theorem flag (P : Prop) : Rep p .Bool (judged P) := by
  unfold judged
  exact ⟨_,rfl⟩

def operands : SpecBinOp → Schema.Ty → Schema.Ty → Schema.Ty → Bool
  | .Add,.MathInt,.MathInt,.MathInt | .Sub,.MathInt,.MathInt,.MathInt => true
  | .Lt,.MathInt,.MathInt,.Bool | .Le,.MathInt,.MathInt,.Bool
  | .Gt,.MathInt,.MathInt,.Bool | .Ge,.MathInt,.MathInt,.Bool => true
  | .And,.Bool,.Bool,.Bool | .Or,.Bool,.Bool,.Bool
  | .Implies,.Bool,.Bool,.Bool | .Iff,.Bool,.Bool,.Bool => true
  | .Eq,a,b,.Bool | .Ne,a,b,.Bool =>
    decide (a = b) && (integral a || decide (a = .Bool ∨ a = .Seq (.Int .U64)))
  | _,_,_,_ => false

noncomputable def binary (op : SpecBinOp) (x y : Image) : Option Image :=
  match op,x,y with
  | .Add,.node (.int a) [],.node (.int b) [] => some (.int (a+b))
  | .Sub,.node (.int a) [],.node (.int b) [] => some (.int (a-b))
  | .Lt,.node (.int a) [],.node (.int b) [] => some (judged (a < b))
  | .Le,.node (.int a) [],.node (.int b) [] => some (judged (a ≤ b))
  | .Gt,.node (.int a) [],.node (.int b) [] => some (judged (a > b))
  | .Ge,.node (.int a) [],.node (.int b) [] => some (judged (a ≥ b))
  | .And,.node (.bool a) [],.node (.bool b) [] => some (judged (a = true ∧ b = true))
  | .Or,.node (.bool a) [],.node (.bool b) [] => some (judged (a = true ∨ b = true))
  | .Implies,.node (.bool a) [],.node (.bool b) [] => some (judged (a = true → b = true))
  | .Iff,.node (.bool a) [],.node (.bool b) [] => some (judged (a = true ↔ b = true))
  | .Eq,a,b => some (judged (a = b))
  | .Ne,a,b => some (judged (a ≠ b))
  | _,_,_ => none

theorem extensional (xs ys : List Int) : row xs = row ys ↔ xs = ys := by
  constructor
  · intro eq
    have count := congrArg elements eq
    simpa only [elementsRow] using count
  exact fun eq => congrArg row eq

theorem sameValue (ok : (integral t || decide (t = .Bool ∨ t = .Seq (.Int .U64))) = true)
    (left : Rep p t x) (right : Rep p t y) :
    (if isBool p t then (x.yes ↔ y.yes) else x = y) ↔ x = y := by
  rcases Bool.or_eq_true_iff.mp ok with num | other
  · cases t <;> first | contradiction | rfl
  rcases of_decide_eq_true other with rfl | rfl
  · obtain ⟨a,rfl⟩ := left
    obtain ⟨b,rfl⟩ := right
    have bool : isBool p .Bool = true := rfl
    simp [bool,Image.yes,Image.bool]
  rfl

theorem computed (ok : operands op t u z = true) (left : Rep p t x) (right : Rep p u y) :
    let answer := meanBinary op (isBool p t) x y
    Rep p z answer ∧ binary op x y = some answer := by
  unfold operands at ok
  split at ok <;> try contradiction
  all_goals first
    | (obtain ⟨a,rfl⟩ := left; obtain ⟨b,rfl⟩ := right
       constructor
       · first | exact flag _ | exact ⟨_,rfl⟩
       · first | rfl | simp [binary,meanBinary,Image.yes,Image.bool])
    | (obtain ⟨same,ty⟩ := Bool.and_eq_true_iff.mp ok; cases of_decide_eq_true same
       have eq := propext (sameValue ty left right)
       exact ⟨flag _,by simp only [binary,meanBinary,eq,ne_eq]⟩)

theorem bytePlus (a b : Int) : wordMean .AddWrap .U8 a b = (a+b)%256 := rfl
theorem byteMinus (a b : Int) : wordMean .SubWrap .U8 a b = (a-b)%256 := rfl

#print axioms sameValue
#print axioms computed
#print axioms bytePlus
#print axioms byteMinus
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications
