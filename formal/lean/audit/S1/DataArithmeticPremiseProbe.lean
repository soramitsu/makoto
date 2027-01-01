import DataArithmeticPremiseMethod
import DataCarrierSource
open Makoto.S1 Raw.Full Raw.Full.Goal Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192


private def reject {α : Type} (why : String) : IO α := throw (IO.userError why)

private def controls (p : Schema.Program) (g : Obligation) (i : Nat) : IO Unit := do
  let step := Arithmetic.Premises.extra (Arithmetic.Optional.method 6 3)
  if step p {g with claim := .prop false} || step p {g with claim := .not g.claim} then
    reject s!"{p.package}[{i}] false or reversed"
  if p.package == "divrem" || (p.package == "echo" && i == 112) then
    if step {p with specFns := []} g then reject s!"{p.package}[{i}] absent definitions"
  else if p.package == "echo" && i == 88 then
    let fewer := g.hyps.filter fun t => match t with | .all .. => false | _ => true
    if step p {g with hyps := fewer} then reject "missing read invariants"
  else
    let .all x .MathInt _ := g.claim | reject "expected quantified claim"
    let z := Term.var (.bound x)
    let bad := Term.all x .MathInt ((((Term.int 0).le z).and (z.lt (.int 1))).imp (.prop false))
    if step p {g with claim := bad} then reject s!"{i} nonempty false universal"
  if p.package == "echo" && i ∈ [124,170] then
    let missing := g.hyps.filter fun t => match t with | .all .. => false | _ => true
    if step p {g with hyps := missing} then reject s!"{i} missing prior invariant"
  if p.package == "divrem" && i == 15 && step p {g with hyps := []} then reject "missing divisor"
  if p.package == "divrem" && i == 14 && step p {g with binders := []} then reject "missing type"
  if p.package == "divrem" && i == 16 then
    let .bin .or a (.bin .iff l r) := g.claim | reject "expected sign identity"
    let changed := Term.bin .or a (.bin .and l r)
    if step p {g with claim := changed} then reject "changed sign"

private def priorOpen : List (String × Nat × List Nat × List Nat) :=
  [("divrem",42,[10,13,14,15,16,20,21,22,23,24,25,26,27],[10,13,14,15,16,20,25]),
   ("echo",233,[8,9,10,11,12,15,17,18,21,23,33,44,47,53,55,60,62,63,64,
       66,70,71,72,88,91,101,102,104,106,107,111,112,124,125,127,128,129,130,
       131,137,138,139,140,143,144,146,148,150,152,154,165,170,175,178,179,186,188,
       189,192],[33,88,111,112,124,165,170]),
   ("ledger",77,[8,14,15,26,66,67,70],[]),
   ("search",53,[20,22,27,29,36,37],[20,22]),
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
      if Arithmetic.Premises.extra (Arithmetic.Optional.method 6 3) p g then
        controls p g i
        unless (Arithmetic.Premises.method 6 3).solve p (Carriers.Live.weaken c) do
          reject s!"{name}[{i}] full method"
        newly := newly.push i
    unless newly.toList == expected do reject s!"{name} unexpected positions {newly.toList}"
    tested := tested + positions.length
    solved := solved + newly.size
    IO.println s!"{name} proved {newly.toList}, remaining {positions.length-newly.size}"
    (← IO.getStdout).flush
  unless tested == 98 && solved == 16 do reject "totals"
  IO.println "16/98 newly proved. 53 premise, formula and definition controls passed."
