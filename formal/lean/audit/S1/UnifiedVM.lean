import Unified

open Makoto.S1 CoreVC.Native

private def octets (path : System.FilePath) : IO (List UInt8) := do
  return (← IO.FS.readBinFile path).data.toList

private def inspect (prelude : List UInt8) (root : System.FilePath) : IO Unit := do
  let core ← octets (root/"core.json")
  let manifest ← octets (root/"arith.ofuda")
  let keys := (← (root/"arith.evidence").readDir).toList.map (·.fileName)
  let fs ← keys.mergeSort.mapM fun (name : String) => do
    return (name,← octets (root/"arith.evidence"/name))
  let pkg : Published.Package := ⟨core,manifest,fs⟩
  let some tree := Verify.parse 256 core | throw (IO.userError "Core parse")
  let some p := Schema.decode tree | throw (IO.userError "Core decode")
  let route := if Unified.mixed 64 core then "mixed" else if Extended.aggregates p then "aggregate"
    else if Combined.General.scalar p then "scalar" else "ownership"
  let run := Unified.check 64 Example.kernel prelude
  unless run pkg && run {pkg with files := fs.reverse} do
    throw (IO.userError s!"unexpected refusal {root}")
  if run {pkg with core := core ++ [0]} || run {pkg with core := []} ||
     run {pkg with ofuda := manifest.drop 1} || run {pkg with files := fs.tail} then
    throw (IO.userError s!"accepted altered package {root}")
  IO.println s!"{route} {fs.length} {p.fns.length-5} 4 rejected edits"

def main (args : List String) : IO Unit := do
  let prelude :: folders := args | throw (IO.userError "expected prelude and packages")
  let bytes ← octets prelude
  for folder in folders do inspect bytes folder
