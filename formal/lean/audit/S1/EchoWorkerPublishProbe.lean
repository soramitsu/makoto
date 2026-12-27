import EchoWorkerPublish
import HostReadyInputs

/-! Two connections with incomplete first reads. The second record of
    each may acknowledge more bytes than its own receive count. -/
open Makoto.S1 Schema Raw Full HostLive HostLive.Samples StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192

private def chunk (got put : Nat) : Worker.Record :=
  ⟨List.replicate got 0,List.replicate put 0,1⟩

private def calls (xs : List Worker.Record) := xs.map (Worker.report 1)

private def test (p : Schema.Program) (xs : List Worker.Record) (r s : Nat) : IO Unit := do
  let .ok v := EchoLock.replay p ⟨26,2⟩ 26 (EchoLock.stats 0 0) (calls xs)
    | failCase "counter execution"
  unless v == EchoLock.stats r s do failCase "counter totals"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected echo.json"
  let p ← program path
  unless EchoLock.Record.recognized p do failCase "record callback"
  let a := chunk 5 0
  let b := chunk 1 6
  let c := chunk 2 0
  let d := chunk 2 4
  for xs in [[a,b,c,d],[a,c,b,d],[a,c,d,b],[c,a,b,d],[c,a,d,b],[c,d,a,b]] do
    test p xs 10 10
  test p [b,a,c,d] 10 5
  test p [d,c,a,b] 10 8
  for (steps,depth,fuel) in [(0,2,26),(26,1,26),(26,2,0)] do
    match EchoLock.replay p ⟨steps,depth⟩ fuel (EchoLock.stats 0 0) (calls [a,b]) with
    | .ok _ => failCase "insufficient budget"
    | .error _ => pure ()
  IO.println "Echo mutex replay, 6 ordered merges, 2 early acknowledgments and 3 budget failures."
