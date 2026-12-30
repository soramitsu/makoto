import DataArithmeticReadAlias
open Makoto.S1 Raw.Full Raw.Full.Goal Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192

private def reject {α : Type} (why : String) : IO α := throw (IO.userError why)

private def accepts (vs : List Var) (hs : List Term) (goal : Term) :=
  Arithmetic.ReadAlias.check 3 ⟨none,.assertion,vs,hs,goal⟩

private def controls : IO Unit := do
  let ty := Schema.Ty.Int .U8
  let v : Var := ⟨0,.MathInt,.result⟩
  let w : Var := ⟨1,.MathInt,.result⟩
  let x := Term.var v.name
  let y := Term.var w.name
  let src : Term := .var (.free 2 (.Slice ty))
  let dst : Term := .var (.free 3 (.Slice ty))
  let i : Term := .var (.free 4 .MathInt)
  let j : Term := .var (.free 5 .MathInt)
  let a : Term := .var (.free 6 ty)
  let b : Term := .var (.free 7 ty)
  let write := Term.bin .eq dst (.set false src i (.int 8))
  let distinct := Term.bin .ne x y
  let untouched := Term.bin .eq (.get ty dst j) (.get ty src y)
  let hs := [write,.bin .eq i x,.bin .eq j y]
  unless accepts [v,w] (distinct :: hs) untouched && !accepts [v,w] hs untouched &&
      !accepts [v] (distinct :: hs) untouched && !accepts [] (distinct :: hs) untouched do
    reject "index disequality"
  let atWrite := Term.bin .eq (.get ty dst x) (.int 8)
  let lo := Term.bin .le (.int 0) i
  let hi := Term.bin .lt i (.len src)
  unless accepts [] (lo :: hi :: hs) atWrite &&
      !accepts [] (lo :: hs) atWrite && !accepts [] (hi :: hs) atWrite do
    reject "missing write bound"
  let reads := [Term.bin .eq a (.get ty src i),.bin .eq b (.get ty src j),.bin .eq i x]
  let agree := Term.bin .le a b
  unless accepts [] (.bin .eq j x :: reads) agree &&
      !accepts [] (.bin .eq j y :: reads) agree do reject "different read index"
  let sameSize := Term.bin .le (.len dst) (.len src)
  unless accepts [] hs sameSize && !accepts [] [.bin .eq i x] sameSize do reject "write length"

private def expectedChanges : List (String × List Nat) :=
  [("ledger",[43,51,55,57,62,63,65]),
   ("echo",[45]),
   ("fill",[31])]

def main (args : List String) : IO Unit := do
  let [dir] := args | reject "inputs directory"
  controls
  for (name,positions) in expectedChanges do
    let raw ← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".json")
    let some (p,t,ids) := Generated.Recursive.Search.check raw.data.toList Generated.Recursive.Search.flat 2
      | reject s!"{name} generation"
    unless p.package == name && ids == (if name == "echo" then [10] else []) do reject "entry"
    for i in positions do
      let some c := (published t)[i]? | reject "position"
      let goal := Carriers.Live.weaken c
      unless !(Arithmetic.Division.method 6 3).solve p goal &&
          Arithmetic.ReadAlias.check 3 (Receipts.dutyOf goal) do
        reject s!"{name} at {i} changed"
    IO.println s!"{name} solved additional positions {positions}."
