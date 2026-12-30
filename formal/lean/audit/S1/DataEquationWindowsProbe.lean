import DataEquationEvidence

open Makoto.S1 Raw.Full.Goal Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
set_option autoImplicit false
set_option maxRecDepth 8192

private def expectedCounts : List (String × Nat × Nat) :=
  [("codec",52,49),
   ("crypto",43,40),
   ("divrem",42,30),
   ("echo",233,219),
   ("files",16,16),
   ("fill",54,49),
   ("gate",8,8),
   ("ledger",77,63),
   ("mask",11,11),
   ("octet",11,11),
   ("pair",20,20),
   ("search",53,48),
   ("tls",119,104),
   ("transfer",28,26),
   ("workspace",80,74)]

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "inputs directory")
  let mut total := 0
  let mut direct := 0
  for (name,n,k) in expectedCounts do
    let raw ← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".json")
    let some (p,t,ids) := Generated.Recursive.Search.check raw.data.toList Generated.Recursive.Search.flat 2
      | throw (IO.userError s!"{name} generation")
    let left := pending p 6 t
    let indices := (published t).zipIdx.filterMap fun (g,i) =>
      if settled p 6 g then none else some i
    let want := if name == "echo" then [10] else []
    unless (published t).length == n && left.length == k &&
        left.map Prod.snd == indices && ids == want do
      throw (IO.userError s!"{name} changed position, coverage or scheduler")
    total := total + n
    direct := direct + n - k
  IO.println s!"{expectedCounts.length} packages, {total} public claims, {direct} direct and {total-direct} remaining. Echo task 10."
