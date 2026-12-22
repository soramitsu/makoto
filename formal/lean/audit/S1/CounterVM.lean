import CounterPacket

open Makoto.S1 CoreVC.Native NativeProof CoreJson EvidenceReplay Counter

private def octets (path : System.FilePath) : IO (List UInt8) := do
  return (← IO.FS.readBinFile path).data.toList

private def coefficient : J → Option Int
  | .str txt => txt.toInt?
  | _ => none

private def values {α : Type} (f : J → Option α) : J → Option (List α)
  | .arr xs => xs.mapM f
  | _ => none

private def metadata (statement : String) : J → Option Evidence.Input
  | .arr [.str label,.str kind,.str route,.nat width,branches] => do
    let selector ← match route with
      | "direct" => some EvidenceSource.Selector.direct
      | "bounds" => some .bounds
      | "congruence" => some .congruence
      | _ => none
    return ⟨label,kind,statement,selector,width,← values (values (values coefficient)) branches⟩
  | _ => none

private def zero (r : Receipt) : Option Receipt := do
  let c ← EvidenceRead.read r.bytes
  let ws := c.weights.map fun row => row.map fun _ => 0
  let bytes ← EvidenceWire.canonical {c with weights := ws}
  guard (bytes != r.bytes && (EvidenceRead.read bytes).isSome)
  return {r with bytes := bytes}

private def one (prelude : List UInt8) (out root : System.FilePath) : IO Unit := do
  let core ← octets (root/"core.json")
  let manifest ← octets (root/"arith.ofuda")
  let keys := (← (root/"arith.evidence").readDir).toList.map (·.fileName)
  let fs ← keys.mergeSort.mapM fun (name : String) => do
    return (name,← octets (root/"arith.evidence"/name))
  let pkg : Published.Package := ⟨core,manifest,fs⟩
  let docDir := out/root.fileName.get!
  let some tree := Verify.parse 256 core | throw (IO.userError "Core parse")
  let some p := Schema.decode tree | throw (IO.userError "Core schema")
  let some (_,block) := Aggregate.declarations p.types | throw (IO.userError "type declarations")
  unless (← IO.FS.readFile (root/"definitions.txt")) == block do throw (IO.userError "definition block")
  let some (.arr rows) := Verify.parse 256 (← octets (docDir/"rows.json")) |
    throw (IO.userError "matrix rows")
  let gs ← rows.zipIdx.mapM fun (x,i) => do
    let s ← IO.FS.readFile (docDir/(toString i ++ ".txt"))
    let some g := metadata s x | throw (IO.userError "matrix encoding")
    return g
  let some doc := Verify.parse 256 manifest | throw (IO.userError "Ofuda parse")
  let some h := Aggregate.header doc | throw (IO.userError "Ofuda index")
  let some rs := Published.attach fs h.rows | throw (IO.userError "missing receipts")
  let mut n := 0
  let mut branches := 0
  for g in gs, r in rs do
    unless Evidence.one h.base g r do throw (IO.userError s!"replay failed {g.name}")
    let some changed := zero r | throw (IO.userError "expected nonzero weights")
    let zeros := g.signed.map (fun m => m.map fun row => row.map fun _ => 0)
    if Evidence.one h.base g changed || Evidence.one h.base {g with signed := zeros} r ||
       Evidence.one h.base {g with name := g.name ++ "x"} r then
      throw (IO.userError "accepted altered row")
    n := n+1
    branches := branches+g.signed.length
  let run := Packet.check 64 prelude
  unless n == fs.length && run pkg gs && run {pkg with files := fs.reverse} gs do
    throw (IO.userError "combined check")
  let first::rest := gs | throw (IO.userError "empty")
  if run pkg gs.tail || run pkg gs.reverse ||
    run pkg ({first with statement := first.statement ++ " "}::rest) ||
    run {pkg with files := fs.tail} gs || run {pkg with files := fs ++ fs} gs ||
    run {pkg with core := core ++ [0]} gs || run {pkg with ofuda := manifest.drop 1} gs ||
    Packet.check 64 (prelude ++ [0]) pkg gs || Packet.check 0 prelude pkg gs then
    throw (IO.userError "accepted altered package")
  let mutations ← (docDir/"mutations").readDir
  for file in mutations do
    let bad ← octets file.path
    let some edited := Verify.parse 256 bad | throw (IO.userError "control parse")
    let some program := Schema.decode edited | throw (IO.userError "control schema")
    unless decide (Windows.CoreBytes.encode 256 edited = some (Verify.packBytes bad)) do
      throw (IO.userError "noncanonical control")
    if (Read.check 64 program).isSome then throw (IO.userError s!"accepted control {file.fileName}")
  IO.println s!"{root.fileName.get!} {n} receipts, {branches} branches, {mutations.size} Core edits, {3*n} row edits"

def main (args : List String) : IO Unit := do
  let prelude :: out :: folders := args | throw (IO.userError "expected prelude, work and packages")
  let bytes ← octets prelude
  for folder in folders do one bytes out folder
