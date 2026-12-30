import DataArithmeticGroundMethod
import DataCarrierSource
open Makoto.S1 Raw.Full Raw.Full.Goal Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192


open Arithmetic.ClosedTerms

private def reject {α : Type} (why : String) : IO α := throw (IO.userError why)

private def verdict (p : Schema.Program) (fuel : Nat) (t : Term) : Option Bool :=
  (truth p fuel (fun _ => none) t).map Subtype.val

private def controls (p : Schema.Program) : IO Unit := do
  let ty := Schema.Ty.Option .MathInt
  let v := Term.var (.bound 2)
  let selected := Term.node ty .some (.cons (.int 5) .nil)
  let pick := fun name => Term.pick ty (some 1) (some name) selected (v.eq (.int 5)) (.prop false)
  let all := fun n => Term.all 2 .MathInt ((((Term.int 0).le v).and (v.lt (.int n))).imp
    (v.lt (.int 3)))
  let unresolved := Term.app p.specFns.length .nil
  unless verdict p 48 (pick 2) == some true && verdict p 48 (pick 3) == none &&
      verdict p 48 (all 3) == some true && verdict p 48 (all 4) == some false &&
      verdict p 48 (all 65) == none && verdict p 48 (.not unresolved) == none &&
      verdict p 1 (.not (.prop false)) == none do reject "branch, scope or finite bound"
  let shadow := Term.pick ty (some 1) (some 2) selected (all 3) (.prop false)
  unless verdict p 48 shadow == some true do reject "shadowing"

private def priorOpen : List (String × Nat × List Nat × List Nat) :=
  [("divrem",42,[10,13,14,15,16,18,19,20,21,22,23,24,25,26,27,29,31,33,35,37,39,41],[29,31,33,35,37,39,41]),
   ("echo",233,[8,9,10,11,12,15,17,18,21,23,33,44,47,53,55,60,62,63,64,
       66,70,71,72,82,88,91,101,102,104,106,107,111,112,124,125,127,128,129,
       130,131,137,138,139,140,143,144,146,148,150,152,154,155,156,157,158,159,165,
       170,175,178,179,186,188,189,192,211,216,218,220],[211,216,218,220]),
   ("fill",54,[13,18,24,33,36,40,41,50,53],[50,53]),
   ("ledger",77,[8,14,15,26,66,67,70],[]),
   ("search",53,[3,4,5,6,7,8,10,11,12,13,14,15,20,22,27,29,36,37,39,42,45,48,49,51,52],[3,4,5,6,7,8,10,12,14,39,42,45,48,49,51,52]),
   ("workspace",80,[8,52,53,54,55,56,57,58,59,60,61,62,70,76,79],[76,79])]

def main (args : List String) : IO Unit := do
  let [dir] := args | reject "input directory"
  let mut tested := 0
  let mut solved := 0
  for (name,size,positions,expected) in priorOpen do
    let raw ← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".json")
    let some (p,t,ids) := Carriers.Live.inspect raw.data.toList Generated.Recursive.Search.flat 2 64
      | reject s!"{name} generation or domain"
    unless p.package == name && ids == (if name == "echo" then [10] else []) &&
        (published t).length == size do reject "input rows"
    controls p
    let cs := published t
    let mut newly := #[]
    for i in positions do
      let some c := cs[i]? | reject "index"
      let g := Receipts.dutyOf (Carriers.Live.weaken c)
      if additional p 6 3 g then
        let closed := applyAliases 9 g.hyps g.claim
        unless verdict p 48 (.not closed) == some false do reject s!"{name}[{i}] polarity"
        if check p 0 closed then reject s!"{name}[{i}] exhausted fuel"
        unless (Arithmetic.ClosedTerms.method 6 3).solve p (Carriers.Live.weaken c) do
          reject s!"{name}[{i}] full method"
        newly := newly.push i
    unless newly.toList == expected do reject s!"{name} unexpected positions {newly.toList}"
    tested := tested + positions.length
    solved := solved + newly.size
    IO.println s!"{name} proved {newly.toList}, remaining {positions.length-newly.size}"
    (← IO.getStdout).flush
  unless tested == 147 && solved == 31 do reject "totals"
  IO.println "31/147 previously open claims proved. Polarity, bound, fuel and scope controls passed."
