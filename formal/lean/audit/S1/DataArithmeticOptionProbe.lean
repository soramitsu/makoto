import DataArithmeticOptionMethod
import DataCarrierSource
open Makoto.S1 Raw.Full Raw.Full.Goal Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192


private def reject {α : Type} (why : String) : IO α := throw (IO.userError why)

private def reverseResult : Term → Option Term
  | .bin .and a b => do return (← reverseResult a).and b
  | .bin .eq a b => some (.bin .ne a b)
  | .bin .ne a b => some (a.eq b)
  | _ => none

private def alterTag : Term → Term
  | .pick ty _ id x y z => .pick ty (some 0) id x y z
  | a => a

private def controls (p : Schema.Program) (g : Obligation) (i : Nat) : IO Unit := do
  let some opposite := reverseResult g.claim | reject "option comparison"
  let accepts := Arithmetic.Optional.extra p 6 3
  let changed := g.hyps.map alterTag
  if changed == g.hyps || accepts {g with hyps := changed} ||
      accepts {g with claim := opposite} || accepts {g with binders := []} ||
      Arithmetic.Optional.extra p 0 0 g then reject s!"{p.package}[{i}] arm, outcome, scope or fuel"
  if p.package == "search" then
    let reduced := g.hyps.filter fun h => match h with | .all .. => false | _ => true
    if accepts {g with hyps := reduced} then reject s!"{i} unchecked payload range"
  else if Arithmetic.Optional.extra {p with specFns := []} 6 3 g then
    reject s!"{p.package}[{i}] missing definitions"

private def priorOpen : List (String × Nat × List Nat × List Nat) :=
  [("divrem",42,[10,13,14,15,16,18,19,20,21,22,23,24,25,26,27],[18,19]),
   ("echo",233,[8,9,10,11,12,15,17,18,21,23,33,44,47,53,55,60,62,63,64,
       66,70,71,72,82,88,91,101,102,104,106,107,111,112,124,125,127,128,129,
       130,131,137,138,139,140,143,144,146,148,150,152,154,155,156,157,158,159,165,
       170,175,178,179,186,188,189,192],[82,155,156,157,158,159]),
   ("ledger",77,[8,14,15,26,66,67,70],[]),
   ("search",53,[11,13,15,20,22,27,29,36,37],[11,13,15]),
   ("workspace",80,[8,52,53,54,55,56,57,58,59,60,61,62,70],[])]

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
    let cs := published t
    let mut newly := #[]
    for i in positions do
      let some c := cs[i]? | reject "index"
      let g := Receipts.dutyOf (Carriers.Live.weaken c)
      if Arithmetic.Optional.extra p 6 3 g then
        controls p g i
        unless (Arithmetic.Optional.method 6 3).solve p (Carriers.Live.weaken c) do
          reject s!"{name}[{i}] full method"
        newly := newly.push i
    unless newly.toList == expected do reject s!"{name} unexpected positions {newly.toList}"
    tested := tested + positions.length
    solved := solved + newly.size
    IO.println s!"{name} proved {newly.toList}, remaining {positions.length-newly.size}"
    (← IO.getStdout).flush
  unless tested == 109 && solved == 11 do reject "totals"
  IO.println "11/109 newly proved. 55 changed results, tags, binders, fuel and range or definition controls passed."
