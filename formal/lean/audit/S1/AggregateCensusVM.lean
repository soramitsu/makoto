import Aggregate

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
  let route := if Extended.aggregates p then "aggregate"
    else if Combined.General.scalar p then "scalar" else "ownership"
  let run := Extended.check 64 Example.kernel prelude
  let pass := run pkg
  unless run {pkg with files := fs.reverse} == pass do throw (IO.userError "file order")
  if run {pkg with core := core ++ [0]} || run {pkg with core := []} then
    throw (IO.userError "accepted changed Core")
  let first := (p.fns.drop 5).find? fun f => !Aggregate.user f
  let refusal := if pass then "none" else (first.map (·.name.name)).getD "unknown"
  IO.println s!"{route} {pass} {fs.length} {p.fns.length-5} {refusal}"

def main (args : List String) : IO Unit := do
  let prelude :: folders := args | throw (IO.userError "expected prelude and packages")
  let bytes ← octets prelude
  for folder in folders do inspect bytes folder
