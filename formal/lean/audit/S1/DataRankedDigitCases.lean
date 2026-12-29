import DataRankedClosed
import DataRankedCases

/-! Solve a pair of interleaved digit recurrences and their caller.
    The final check needs no assignment on remaining rows. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Controls
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def math (k : SpecKind) : Spec := ⟨k,.MathInt,sp⟩

def digits (i : Nat) (base : String) (cut : Bool) (step := "1") (arg := 2) : SpecFn :=
  let data : Spec := ⟨.Local 0,.Seq (.Int .U8),sp⟩
  let index : Spec := ⟨.SeqIndex data (x 1),.Int .U8,sp⟩
  let d := math (.Lift index)
  let digit := if cut then math (.Binary .Mod d (lit "2")) else d
  let recur := math (.Call i [data,math (.Binary .Add (x 1) (lit step)),sub arg "1"])
  let mul := math (.Binary .Mul (lit base) recur)
  let body := math (.If (prop (.Binary .Eq (x 2) (lit "0"))) (lit "0")
    (math (.Binary .Add digit mul)))
  let f := decl (if cut then "cut" else "whole") [0,1,2] body
  {f with ret := .MathInt,locals := f.locals.modify 0 (fun l => {l with ty := .Seq (.Int .U8)})}

def decoded : Program :=
  let args : List Spec := [⟨.SeqEmpty,.Seq (.Int .U8),sp⟩,lit "0",lit "-1"]
  let sum := math (.Binary .Add (math (.Call 0 args)) (math (.Call 2 args)))
  let use := {decl "caller" [] sum with ret := .MathInt,recursive := false}
  ⟨"radix",["main"],[],[],[digits 0 "2" false,use,digits 2 "3" true],[],[],[],none⟩

def schedule : Plan := ⟨fun i => if i == 1 then 1 else 0,fun _ => 2⟩

theorem decodeBoth : Foundation.closed decoded (fun i => (Digits.code decoded i).isSome)
    (fun _ => false) schedule = true := by cbv

theorem allSolutions : ∃ M, Follows decoded M := by
  refine (Foundation.possible (Digits.valid decoded)
    (Bool.and_eq_true_iff.mp decodeBoth).1).mpr ⟨⟨fun _ _ => .unit,fun _ _ => False⟩,?_⟩
  intro i f xs hit no
  contradiction

theorem badDigits :
    (Digits.read 0 (digits 1 "2" false)).isNone = true ∧
    (Digits.read 0 (digits 0 "0" false)).isNone = true ∧
    (Digits.read 0 (digits 0 "1" false)).isNone = true ∧
    (Digits.read 0 (digits 0 "-1" true)).isNone = true ∧
    (Digits.read 0 (digits 0 "2" false "0")).isNone = true ∧
    (Digits.read 0 (digits 0 "2" true "1" 1)).isNone = true ∧
    (Digits.read 0 {digits 0 "2" true with params := [0,2,1]}).isNone = true ∧
    Foundation.check decoded (fun i => (Digits.code decoded i).isSome) (fun _ => true)
      schedule = false := by cbv

#print axioms decodeBoth
#print axioms allSolutions
#print axioms badDigits
end Makoto.S1.Raw.Full.Goal.Ranked.Controls
