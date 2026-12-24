import AggregateLedger
import AggregateRaw

open Makoto.S1 CoreVC.Native NativeProof CoreJson EvidenceReplay
open Makoto.S1.Aggregate

private def octets (path : System.FilePath) : IO (List UInt8) := do
  return (← IO.FS.readBinFile path).data.toList

private def zero (r : Payload) : Option Payload := do
  let c ← CoreVC.Native.original r.2
  let ws := c.weights.map fun row => row.map fun _ => 0
  let bytes ← EvidenceWire.canonical {c with weights := ws}
  guard (bytes != r.2 && (CoreVC.Native.original bytes).isSome)
  return (r.1,bytes)

private def inspectFolder (prelude : List UInt8) (out root : System.FilePath) : IO Unit := do
  let core ← octets (root/"core.json")
  let ofuda ← octets (root/"arith.ofuda")
  let keys := (← (root/"arith.evidence").readDir).toList.map (·.fileName)
  let fs ← keys.mergeSort.mapM fun (name : String) => do
    return (name,← octets (root/"arith.evidence"/name))
  let pkg : Published.Package := ⟨core,ofuda,fs⟩
  let some tree := Verify.parse 256 core | throw (IO.userError "Core parse")
  let some p := Schema.decode tree | throw (IO.userError "Core decode")
  let some doc := Verify.parse 256 ofuda | throw (IO.userError "Ofuda parse")
  let some h := Aggregate.header doc | throw (IO.userError "Ofuda index")
  let some rs := Published.attach fs h.rows | throw (IO.userError "missing receipts")
  let some d := Identity.labels doc | throw (IO.userError "toolchain labels")
  let some gen := generate p | throw (IO.userError "regeneration")
  let some graph := Loans.Nested.Borrow.Sequence.graph p | throw (IO.userError "graph")
  let ps := payloads rs
  let base := h.base
  let gs := gen.goals
  let dir := out/root.fileName.get!
  let some data := Verify.parse 256 (← octets (dir/"syntax.json")) | throw (IO.userError "syntax parse")
  let some (.arr xs) := field data "goals" | throw (IO.userError "raw goals")
  unless decide (Aggregate.Bound prelude pkg d h gen) do throw (IO.userError "identity")
  unless series base gs ps do throw (IO.userError "replay")
  unless Raw.series base gs ps xs do throw (IO.userError "syntax replay")
  unless complete p graph && inhabited p do throw (IO.userError "inputs")
  unless verify p graph (oracle base gs ps) gen.calls do throw (IO.userError "procedure verification")
  unless Aggregate.check p prelude pkg &&
      Aggregate.check p prelude {pkg with files := fs.reverse} do throw (IO.userError "package")
  IO.FS.writeFile (dir/"definitions.txt") gen.definitions
  let (key,payload)::_ := fs | throw (IO.userError "expected one receipt")
  let edits : List Published.Package := [
    {pkg with files := fs.tail},
    {pkg with files := fs ++ [(key,payload)]},
    {pkg with files := (key,payload ++ [0]) :: fs.tail},
    {pkg with files := (key,[]) :: fs.tail},
    {pkg with files := (key ++ "0",payload) :: fs.tail},
    {pkg with ofuda := ofuda.drop 1}]
  for edit in edits do
    if Aggregate.check p prelude edit then throw (IO.userError "accepted package edit")
  if Aggregate.check p (prelude ++ [0]) pkg then throw (IO.userError "accepted changed prelude")
  if series base gs ps.tail || series base gs (ps ++ ps) || Raw.series base gs ps xs.tail ||
      (ps.length > 1 && series base gs ps.reverse) then throw (IO.userError "accepted changed sequence")
  let mut n := 0
  for a in gs, r in ps, x in xs do
    IO.FS.writeFile (dir/a.label) a.statement
    let leaf := Aggregate.leaf a (ticket base a r)
    let matrices := leaf.rows.map fun rows => rows.map fun row =>
      (List.range (leaf.width + 1)).map row
    IO.FS.writeFile (dir/(a.label ++ ".json")) (toString matrices)
    let some edit := zero r | throw (IO.userError "expected nonzero certificate")
    let missing := {a with ctx := {a.ctx with aliases := [], facts := []}}
    let some src := Raw.read a x | throw (IO.userError "raw row")
    let bad := Raw.original base a r {src with hyps := []}
    let table := oracle base gs ps
    let shortened := fun i site => if (i,site) = a.key then none else table i site
    if (grant base a edit).isSome || Raw.check base a edit x ||
        (grant base {a with index := a.width} r).isSome || (grant base missing r).isSome ||
        (checkTicket a bad).isSome ||
        verify p graph shortened gen.calls then throw (IO.userError "accepted changed row")
    n := n+1
  unless n == fs.length do throw (IO.userError "missed receipt")
  IO.println s!"{root.fileName.get!} {n} receipts, {p.fns.length-5} declarations, calls {gen.calls}, {6*n} rejected row edits"

def main (args : List String) : IO Unit := do
  let prelude :: out :: folders := args | throw (IO.userError "expected prelude, work and packages")
  let bytes ← octets prelude
  for folder in folders do inspectFolder bytes out folder
