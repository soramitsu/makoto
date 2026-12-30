import DataArithmeticExpansion
import DataCarrierSource
open Makoto.S1 Raw.Full Raw.Full.Goal Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192

private def expectedOpen : List (String × Nat × List Nat) :=
  [("codec",52,[]),
   ("crypto",43,[]),
   ("divrem",42,[10,13,14,15,16,18,19,20,21,22,23,24,25,26,27,29,31,33,35,37,39,41]),
   ("echo",233,[8,9,10,11,12,15,17,18,21,23,33,44,47,53,55,60,62,63,64,66,70,71,72,82,88,91,
     101,102,104,106,107,111,112,124,125,127,128,129,130,131,137,138,139,140,143,144,146,148,150,
     152,154,155,156,157,158,159,165,170,175,178,179,186,188,189,192,211,216,218,220]),
   ("files",16,[]),
   ("fill",54,[13,18,24,33,36,40,41,50,53]),
   ("gate",8,[]),
   ("ledger",77,[8,14,15,26,66,67,70]),
   ("mask",11,[]),
   ("octet",11,[]),
   ("pair",20,[]),
   ("search",53,[3,4,5,6,7,8,10,11,12,13,14,15,20,22,27,29,36,37,39,42,45,48,49,51,52]),
   ("tls",119,[]),
   ("transfer",28,[]),
   ("workspace",80,[8,52,53,54,55,56,57,58,59,60,61,62,70,76,79])]

private def reject {α : Type} (why : String) : IO α := throw (IO.userError why)

def main (args : List String) : IO Unit := do
  let [dir] := args | reject "input directory"
  let s := Arithmetic.Expansion.method 6 3
  let mut rowCount := 0
  let mut publicCount := 0
  let mut solvedCount := 0
  let mut allSolved := 0
  let mut falseCount := 0
  for (name,sizeExpected,positions) in expectedOpen do
    let raw ← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".json")
    let some (p,t,ids) := Carriers.Live.inspect raw.data.toList Generated.Recursive.Search.flat 2 64
      | reject s!"{name} generation or domain"
    unless p.package == name && ids == (if name == "echo" then [10] else []) do reject "entry"
    let size := (published t).length
    let all := Carriers.rows t
    let indices := (Carriers.Live.work s p t).map Prod.snd
    let unresolved := indices.filter (· < size)
    let more := indices.filter (· ≥ size)
    unless size == sizeExpected && unresolved == positions && more.isEmpty &&
        Arithmetic.Instances.localLaws p t do
      reject s!"{name} changed public positions {unresolved}"
    rowCount := rowCount + all.length
    publicCount := publicCount + size
    solvedCount := solvedCount + size - unresolved.length
    allSolved := allSolved + all.length - indices.length
    for c in all do
      let bad := Carriers.refutation (Carriers.variables c)
      if s.solve p (Carriers.Live.weaken (.obligation bad)) then reject s!"{name} false row accepted"
      falseCount := falseCount + 1
    let extras := all.length - size
    IO.println (s!"{name} public {size-unresolved.length}/{size}, internal " ++
      s!"{extras-more.length}/{extras}, open internal positions {more}")
    (← IO.getStdout).flush
  unless publicCount == 847 && solvedCount == 700 && allSolved == 705 && rowCount == 852 && falseCount == 852 do
    reject "wrong totals"
  IO.println (s!"{expectedOpen.length} packages, {allSolved}/{rowCount} total, " ++
    s!"{solvedCount}/{publicCount} public, {falseCount} false rows rejected.")
