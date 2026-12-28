import StatsRefinementTerms

/-! Small kernel decisions for the declaration, the two supported widths,
    the erased static representation and rejected updates. -/
namespace Makoto.S1.Raw.Full.StatsRefinement.Cases
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

private def s : Span := ⟨0,0,0⟩
private def readField (t : IntTy) (j : Nat) (b : Nat := 0) : Spec :=
  ⟨.Lift ⟨.Field ⟨.SelfValue,.Struct b,s⟩ j,.Int t,s⟩,.MathInt,s⟩

private def order (t : IntTy) (a b : Nat) (op := SpecBinOp.Le) : Spec :=
  ⟨.Binary op (readField t a) (readField t b),.Bool,s⟩

private def mk (t u : IntTy) (e : Spec) (base := Ty.Struct 0) (extra : List FieldDef := []) : Program :=
  let d : StructDef := ⟨⟨"m","pair"⟩,[⟨"a",.Int t⟩,⟨"b",.Int u⟩] ++ extra,false,false,none,s⟩
  let r : RefineDef := ⟨⟨"m","ordered"⟩,base,e,s⟩
  ⟨"m",[],[.Struct d,.Refine r],[],[],[],[],[],none⟩

private def p (t : IntTy) := mk t t (order t 1 0)
private def l (t : IntTy) : Layout := ⟨0,t⟩
private def check (t : IntTy) (x y : Int) := accepts (p t) 1 (value (l t) x y)

theorem declarations :
    recognize (p .U64) 1 = some (l .U64) ∧ recognize (p .U32) 1 = some (l .U32) ∧
    recognize (p .I64) 1 = none ∧ recognize (p .U8) 1 = none ∧
    recognize (mk .U64 .U32 (order .U64 1 0)) 1 = none ∧
    recognize (mk .U64 .U64 (order .U64 1 0) (.Refined 1)) 1 = none ∧
    recognize (mk .U64 .U64 (order .U64 1 0) (.Struct 0) [⟨"c",.Int .U64⟩]) 1 = none ∧
    recognize (p .U64) 0 = none ∧ recognize (p .U64) 2 = none := by decide

theorem predicates :
    recognize (mk .U64 .U64 (order .U64 0 1)) 1 = none ∧
    recognize (mk .U64 .U64 (order .U64 1 1)) 1 = none ∧
    recognize (mk .U64 .U64 (order .U64 1 0 .Lt)) 1 = none ∧
    recognize (mk .U64 .U64 (order .U32 1 0)) 1 = none ∧
    recognize (mk .U64 .U64 ⟨.Binary .Le (readField .U64 1 2) (readField .U64 0),.Bool,s⟩) 1 = none ∧
    recognize (mk .U64 .U64 ⟨.Bool true,.Bool,s⟩) 1 = none := by decide

theorem values :
    check .U64 0 0 = true ∧ check .U64 (2^64-1) (2^64-1) = true ∧
    check .U32 (2^32-1) 1 = true ∧ check .U32 (2^32) 1 = false ∧
    check .U64 (2^64) 1 = false ∧ check .U64 0 (-1) = false ∧
    accepts (p .U64) 1 (value (l .U32) 3 2) = false ∧
    accepts (p .U64) 1 (value ⟨1,.U64⟩ 3 2) = false ∧
    accepts (p .U64) 1 (.node (.record 0) [number 3 .U64,empty]) = false := by decide

/-- A real machine write can violate the order without violating typing. -/
theorem distinguishing :
    check .U64 3 2 = true ∧
    patch [0] (value (l .U64) 3 2) (number 1 .U64) = some (value (l .U64) 1 2) ∧
    fits (p .U64) false 64 (.Refined 1) (value (l .U64) 1 2) = true ∧
    check .U64 1 2 = false ∧
    patch [1] (value (l .U64) 3 2) (number 4 .U64) = some (value (l .U64) 3 4) ∧
    check .U64 3 4 = false := by decide

theorem saturation :
    saturate (l .U32) (2^32-3) 2 = 2^32-1 ∧
    saturate (l .U64) (2^64-3) 3 = 2^64-1 ∧
    capSent (l .U64) 2 4 5 = 5 ∧
    capSent (l .U64) 2 3 7 = 5 := by decide
end Makoto.S1.Raw.Full.StatsRefinement.Cases
