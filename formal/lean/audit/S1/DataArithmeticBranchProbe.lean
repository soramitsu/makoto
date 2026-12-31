import DataArithmeticBranching
open Makoto.S1 Raw.Full Raw.Full.Goal Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192

private def failed {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def accepts (vs : List Var) (hs : List Term) (t : Term) :=
  Arithmetic.Splicing.supplement 3 ⟨none,.assertion,vs,hs,t⟩

private def controls : IO Unit := do
  let v : Var := ⟨0,.Int .U8,.result⟩
  let x := Term.var v.name
  let flag : Term := .var (.free 1 .Bool)
  let temp : Term := .var (.free 2 .Bool)
  let out : Term := .var (.free 3 .Bool)
  let a : Term := .var (.free 4 (.Slice (.Int .U8)))
  let one := Term.int 1
  let two := Term.int 2
  let three := Term.int 3
  let bounds := [Term.bin .le x three,.bin .ne x three]
  unless accepts [v] bounds (.bin .lt x three) &&
      !accepts [] bounds (.bin .lt x three) &&
      !accepts [v] [.bin .le x three] (.bin .lt x three) do failed "typed disequality"
  let claim := Term.bin .le two (.len (.part a one three))
  unless accepts [] [.bin .le three (.len a)] claim &&
      !accepts [] [.bin .le two (.len a)] claim do failed "slice too short"
  let choice := Term.bin .or (.bin .eq x three) (.bin .le x one)
  unless accepts [] [choice,.bin .lt x three] (.bin .le x one) &&
      !accepts [] [choice] (.bin .le x one) do failed "unproved disjunction"
  let positive := Term.bin .eq flag Term.yes
  let negative := Term.bin .eq flag Term.no
  let guards := [Term.bin .eq flag (.test false (.bin .lt x three)),.bin .or positive negative,
    .bin .imp positive (.bin .eq temp Term.yes),.bin .imp positive (.bin .eq out temp)]
  let goal := Term.bin .le three x
  unless accepts [] (guards ++ [.bin .eq out Term.no]) goal &&
      !accepts [] (guards ++ [.bin .eq out Term.yes]) goal do failed "Boolean branch"

private def expectedChanges : List (String × List Nat) :=
  [("workspace",[5]),
   ("ledger",[2,9,10,13]),
   ("tls",[9,10,17,21,24,27,33,36,39,42,45,52,54,56,58,87,89,91,93,95,96,98]),
   ("echo",[56,74,76,77,79,141,145,160,168,172,174])]

def main (args : List String) : IO Unit := do
  let [dir] := args | failed "inputs directory"
  controls
  for (name,positions) in expectedChanges do
    let raw ← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".json")
    let some (p,t,ids) := Generated.Recursive.Search.check raw.data.toList Generated.Recursive.Search.flat 2
      | failed s!"{name} generation"
    unless p.package == name && ids == (if name == "echo" then [10] else []) do failed "entry"
    for i in positions do
      let some c := (published t)[i]? | failed "missing position"
      let goal := Carriers.Live.weaken c
      unless !(Arithmetic.Splicing.method 6 3).solve p goal &&
          Arithmetic.Splicing.supplement 3 (Receipts.dutyOf goal) do
        failed s!"{name} at {i} changed"
    for i in (if name == "workspace" then [48] else if name == "echo" then [24] else []) do
      let some c := (published t)[i]? | failed "missing guarded position"
      let goal := Carriers.Live.weaken c
      unless !(Arithmetic.method 6 3).solve p goal &&
          Arithmetic.Splicing.checkGoal 3 (Receipts.dutyOf goal) do
        failed s!"{name} guarded result at {i} changed"
    IO.println s!"{name} solved additional positions {positions}."
