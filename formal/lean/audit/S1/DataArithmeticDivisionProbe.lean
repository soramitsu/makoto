import DataArithmeticDivision
open Makoto.S1 Raw.Full Raw.Full.Goal Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192

private def reject {α : Type} (why : String) : IO α := throw (IO.userError why)

private def accepts (vs : List Var) (hs : List Term) (goal : Term) :=
  Arithmetic.Division.applyRules 3 ⟨none,.assertion,vs,hs,goal⟩

private def controls : IO Unit := do
  let v : Var := ⟨0,.MathInt,.result⟩
  let w : Var := ⟨1,.MathInt,.result⟩
  let x := Term.var v.name
  let y := Term.var w.name
  let q : Term := .var (.free 2 .MathInt)
  let d : Term := .var (.free 3 .MathInt)
  let m : Term := .var (.free 4 .MathInt)
  let zero := Term.int 0
  let base := Term.int 8
  let pack (lo hi : Term) := Term.bin .add lo (.bin .mul base hi)
  let low (a : Term) := Term.bin .mod a base
  let high (a : Term) := Term.bin .div a base
  let radix := Term.bin .eq (pack (low x) (high x)) x
  unless accepts [v] [] radix && !accepts [] [] radix &&
      !accepts [v] [] (.bin .eq (pack (low x) (high y)) x) do reject "reconstruction"
  let digit := Term.bin .and (.bin .le zero x) (.bin .lt x base)
  let changed := Term.bin .and (.bin .le zero x) (.bin .le x base)
  let rem := Term.bin .eq (low (pack x y)) x
  let div := Term.bin .eq (high (pack x y)) y
  unless accepts [v,w] [digit] rem && accepts [v,w] [digit] div &&
      !accepts [v,w] [changed] rem && !accepts [v,w] [changed] div &&
      !accepts [v] [digit] div do reject "digit or scalar domain"
  let span (a : Term) (lo hi : Int) : Term :=
    .bin .and (.bin .le (.int lo) a) (.bin .le a (.int hi))
  let bound := span x (-24) 31
  let range := [bound,Term.bin .eq q (high x)]
  unless accepts [] range (span q (-3) 3) && !accepts [] range (span q (-2) 3) &&
      !accepts [] [bound,.bin .eq q (.bin .div x zero)] (span q (-3) 3) do reject "quotient"
  let facts (ord divisor : Term) := [ord,Term.bin .eq d (.bin .sub y x),
    .bin .eq q (.bin .div d divisor),.bin .eq m (.bin .add x q)]
  let lt := Term.bin .lt x y
  let between := Term.bin .and (.bin .le x m) (.bin .lt m y)
  unless accepts [] (facts lt (.int 2)) between &&
      !accepts [] (facts (.bin .le x y) (.int 2)) between &&
      !accepts [] (facts lt (.int 1)) between do reject "half-open midpoint"
  let above := Term.bin .le (.bin .add x y) m
  let goal := Term.bin .le zero m
  unless accepts [] [.bin .le zero x,.bin .le zero y,above] goal &&
      !accepts [] [.bin .le zero y,above] goal do reject "nonnegative sum"

private def expectedChanges : List (String × List Nat) :=
  [("codec",[6,9,11,26]),
   ("search",[25,28,30,34]),
   ("echo",[39,40,46,50,52])]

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
      unless !(Arithmetic.Bands.refined 6 3).solve p goal &&
          Arithmetic.Division.applyRules 3 (Receipts.dutyOf goal) do
        reject s!"{name} at {i} changed"
    IO.println s!"{name} solved additional positions {positions}."
