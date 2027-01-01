import DataArithmeticIntervals
open Makoto.S1 Raw.Full Raw.Full.Goal Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192

private def reject {α : Type} (why : String) : IO α := throw (IO.userError why)

private def accepts (hs : List Term) (t : Term) :=
  Arithmetic.Bands.accept ⟨none,.assertion,[],hs,t⟩

private def controls : IO Unit := do
  let x : Term := .var (.free 0 .MathInt)
  let y : Term := .var (.free 1 .MathInt)
  let z : Term := .var (.free 2 .MathInt)
  let window (t : Term) (lo hi : Int) : Term :=
    .bin .and (.bin .le (.int lo) t) (.bin .le t (.int hi))
  let product := Term.bin .mul (.int (-4)) y
  let total := Term.bin .sub (.bin .add z x) (.int 5)
  let alias := Term.bin .eq y x
  let store := Term.bin .eq z product
  let data := [window x (-3) 9,alias,window y (-1000) 1000,store]
  unless accepts data (window product (-36) 12) && accepts data (window total (-44) 16) &&
      !accepts data (window product (-35) 12) &&
      !accepts data (window product (-36) 11) &&
      !accepts [window x (-3) 9,store] (window product (-36) 12) do
    reject "signed scaling, alias or interval intersection"
  unless accepts [] (window (.bin .mod x (.int 7)) 0 6) &&
      !accepts [] (window (.bin .mod x (.int 0)) 0 6) &&
      !accepts [] (window (.bin .mod x (.int 7)) 0 5) do reject "remainder limit"
  unless !accepts [window x 0 2] (window (.bin .mul x x) 0 4) do
    reject "unsupported product"

private def expectedChanges : List (String × List Nat) :=
  [("tls",[70,73,74,77,78,81,82,85,86]),
   ("codec",[36])]

def main (args : List String) : IO Unit := do
  let [dir] := args | reject "inputs directory"
  controls
  for (name,positions) in expectedChanges do
    let raw ← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".json")
    let some (p,t,_) := Generated.Recursive.Search.check raw.data.toList Generated.Recursive.Search.flat 2
      | reject s!"{name} generation"
    for i in positions do
      let some c := (published t)[i]? | reject "position"
      let goal := Carriers.Live.weaken c
      unless !(Arithmetic.Splicing.combined 6 3).solve p goal &&
          Arithmetic.Bands.accept (Receipts.dutyOf goal) do
        reject s!"{name} at {i} changed"
    IO.println s!"{name} solved additional positions {positions}."
