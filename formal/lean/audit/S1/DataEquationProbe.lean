import DataEquationPackage
import DataErasedCompoundCases
import DataRankedPhaseCases

/-! Branches, caller and lemma laws combined with a recursive pair. -/
open Makoto.S1 Schema Raw Full Goal Erased Erased.Interleaved NativeProof
open Table.Compound.Cases
open Quantified.Cases (span integer)
set_option autoImplicit false
set_option maxRecDepth 8192

private def failed {α : Type} (why : String) : IO α := throw (IO.userError why)

private def bytes (p : Schema.Program) : IO (List UInt8) := do
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failed "Core encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private def solved := Table.Compound.Recursive.Resolution.phases ⟨fun _ => 0,fun _ => 0⟩ 2
private def ranked (p : Schema.Program) : Schema.Program :=
  {p with specFns := Ranked.Phase.Cases.good.specFns}

private def question (a b : Spec) : Schema.Program :=
  let goal : Spec := ⟨.Binary .Eq a b,.Bool,span⟩
  let f := Quantified.Cases.decl "symbolic" [Quantified.Cases.arg]
    [stmt 0 (.Ghost (.Assert goal .Auto)),stmt 1 (.Return (some (.Const (.Bool true))))]
  let base := ValidatorBridge.Flow.Entry.Cases.pkg f
  ranked {base with fns := base.fns ++ [Quantified.Cases.caller]}

private def expression (shift : Bool) : Spec :=
  let x := Quantified.Cases.upper
  let arg := if shift then ⟨.Binary .Add x (integer "1"),.MathInt,span⟩ else x
  Ranked.Phase.Cases.prop (.Not (Ranked.Phase.Cases.call 1 arg))

private def intCall (i : Nat) (a b : Spec) : Spec :=
  ⟨.Call i [a,b],.MathInt,span⟩

private def difference (x y : Spec) : Spec :=
  ⟨.Binary .Sub x y,.MathInt,span⟩

private def fn (name : String) (body : Spec) : SpecFn :=
  {Ranked.Phase.Cases.decl name body with
    params := [1,0]
    ret := .MathInt
    locals := [varDecl "y" .MathInt,varDecl "x" .MathInt]}

private def integerPackage (rev swap : Bool) : Schema.Program :=
  let x := atLocal 1 .MathInt
  let y := atLocal 0 .MathInt
  let a := Quantified.Cases.upper
  let b := integer "3"
  let left := intCall 1 a b
  let right := if swap then difference b a else difference a b
  let p := if rev then question right left else question left right
  {p with specFns := [fn "difference" (difference x y),fn "forward" (intCall 0 x y)]}

private def accepts (p : Schema.Program) (rank : Table.Compound.Recursive.Resolution)
    (n : Nat) : IO Bool := do
  let bs ← bytes p
  let some (q,rows) := Table.Compound.Recursive.symbolic bs id rank 64 8 n | return false
  unless (← bytes q) == bs && rows.map (·.2.length) == [0,0,0,0,0,2,1] do
    failed "Core or row order"
  return true

def main : IO Unit := do
  let left := Ranked.Phase.Cases.call 0 Quantified.Cases.upper
  for reverse in [false,true] do
    for changed in [false,true] do
      let right := expression changed
      let p := if reverse then question right left else question left right
      if (← accepts p solved 1) == changed then failed "shifted argument"
      if ← accepts p solved 0 then failed "unfunded call"
      let q := integerPackage reverse changed
      if (← accepts q (.layers id) 2) == changed then failed "exchanged arguments"
      if ← accepts q (.layers id) 1 then failed "short chain"
  IO.println "Checked both directions of two symbolic equations. Rejected four changes and eight short bounds."
