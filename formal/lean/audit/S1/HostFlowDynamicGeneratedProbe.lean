import HostFlowDynamicGeneratedReceipt

/-! Check the route and exact obligation counts using only Core.
    The counts do not supply proofs of the claims. -/
open Makoto.S1 Raw Full HostLive StaticFlow Dynamic Declared
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open Split.Plan.Generated
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (why : String) : IO α := throw (IO.userError why)

private def fixtures : List (String × Nat × Nat × Nat) := [
  ("codec",6,52,1), ("divrem",6,42,0), ("fill",5,54,0), ("ledger",4,77,2),
  ("mask",3,11,2), ("octet",2,11,0), ("pair",2,20,0), ("search",6,53,0),
  ("transfer",5,28,0), ("workspace",3,80,0), ("crypto",4,43,0), ("files",3,16,0),
  ("gate",4,8,0), ("tls",5,119,0), ("echo",16,233,0)]

def main (args : List String) : IO Unit := do
  let [dir] := args | bad "expected a directory containing the fifteen Core files"
  let mut fullCount := 0
  let mut publicRows := 0
  let mut lawCount := 0
  let mut ordinaryCount := 0
  let mut closedCount := 0
  for (name,bodyCount,rowCount,internalCount) in fixtures do
    let bs := (← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".json")).data.toList
    let some (p,t,ids) := Split.Plan.Generated.check bs | bad s!"failed {name}"
    let ordinary := Receipts.Regular.permits p
    unless p.package == name && t.functions.length == bodyCount && (bodies p).length == bodyCount &&
        (published t).length == rowCount && (extra t).length == internalCount &&
        ordinary == !(["crypto","files","gate","tls","echo"].contains name) do
      bad s!"changed source table in {name}"
    if name == "echo" then
      unless ids == [10] && Coverage.Transcript.entryShape p do bad "wrong listener duty"
    else
      unless ids.isEmpty do bad s!"unexpected task in {name}"
      closedCount := closedCount + bodyCount
    if ordinary then
      ordinaryCount := ordinaryCount + 1
    else
      let plan := Split.Plan.discover p
      let changed := {plan with paths := (p.fns.length,[]) :: plan.paths}
      if Split.Plan.validGroups p changed then bad s!"accepted invalid root in {name}"
    if (Split.Plan.Generated.check (bs ++ [10])).isSome then
      bad s!"accepted trailing Core data in {name}"
    for law in extra t do
      if Raw.Full.Goal.Laws.accepts p {law with claim := .prop false} then
        bad s!"accepted changed call law in {name}"
    fullCount := fullCount + bodyCount
    publicRows := publicRows + rowCount
    lawCount := lawCount + internalCount
    IO.println s!"{name} generated {rowCount} public claims, {internalCount} call laws, {bodyCount} bodies, remaining {ids}"
    (← IO.getStdout).flush
  unless fullCount == 74 && publicRows == 847 && lawCount == 5 && ordinaryCount == 10 && closedCount == 58 do
    bad "changed source coverage"
  IO.println "Regenerated 847 claims and five call laws on 74 bodies from Core alone."
  IO.println "Fourteen packages have no residual task. Echo requires its parent at slot 10."
  IO.println "Rejected 15 changed byte streams, five invalid plan roots and five false call laws."
