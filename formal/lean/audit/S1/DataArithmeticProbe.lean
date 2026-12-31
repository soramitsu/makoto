import DataArithmeticMethod
open Makoto.S1 Raw.Full Raw.Full.Goal Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192

private def failed {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def accepts (facts : List Term) (goal : Term) :=
  Arithmetic.extended 3 ⟨none,.assertion,[],facts,goal⟩

private def controls : IO Unit := do
  let x : Term := .var (.free 0 .MathInt)
  let y : Term := .var (.free 1 .MathInt)
  let z : Term := .var (.free 2 .MathInt)
  let n := Term.int 100
  let zero := Term.int 0
  let total := Term.bin .add x y
  let bound := Term.bin .sub n y
  let below := Term.bin .lt total n
  unless accepts [.bin .lt x bound] below && !accepts [.bin .le x bound] below do
    failed "lost strictness"
  let lhs := Term.bin .add (.bin .sub x y) (.bin .add z y)
  unless accepts [] (.bin .eq lhs (.bin .add x z)) &&
      !accepts [] (.bin .eq lhs (.bin .sub x z)) do failed "additive cancellation"
  unless !Arithmetic.balanced (.bin .add x zero) x do failed "unsupported data equality"
  let outside := Term.bin .or (.bin .le x (.int (-1))) (.bin .ge x (.int 1))
  let changed := Term.bin .or (.bin .le x zero) (.bin .ge x (.int 1))
  let nonzero := Term.bin .ne x zero
  unless accepts [outside] nonzero && !accepts [changed] nonzero do failed "missing branch"
  let status := Term.bin .eq (.int 5) x
  let yes := Term.bin .iff status (.bin .le (.int 1) (.int 2))
  let no := Term.bin .iff status (.bin .lt (.int 2) (.int 1))
  unless accepts [yes] status && accepts [no] (.not status) &&
      !accepts [no] status && !accepts [yes] (.not status) do failed "equivalence"
  let nonempty := Term.bin .ne (.len x) zero
  let positive := Term.bin .lt zero (.len x)
  unless accepts [nonempty] positive && !accepts [] positive do failed "length premise"
  let residue := Term.bin .mod x (.int 256)
  unless accepts [] (.bin .lt residue (.int 256)) &&
      !accepts [] (.bin .lt residue (.int 255)) &&
      !accepts [] (.bin .lt (.bin .mod x zero) (.int 256)) do failed "remainder bound"
  unless !Arithmetic.review 0 ⟨none,.assertion,[],[below],below⟩ do failed "empty search"

private def expectedOpen : List (String × Nat × List Nat) :=
  [("codec",52,[2,3,6,7,9,11,12,21,23,26,27,28,36,37,41,43,45,47]),
   ("crypto",43,[12,16,26,27]),
   ("divrem",42,[10,13,14,15,16,18,19,20,21,22,23,24,25,26,27,29,31,33,35,37,39,41]),
   ("echo",233,[8,9,10,11,12,15,17,18,21,23,24,33,39,40,44,45,46,47,50,52,53,55,56,60,62,63,64,
     66,70,71,72,74,76,77,79,82,88,91,101,102,104,106,107,111,112,124,125,127,128,129,130,131,137,
     138,139,140,141,143,144,145,146,148,150,152,154,155,156,157,158,159,160,165,168,170,172,174,175,
     178,179,186,188,189,192,211,216,218,220]),
   ("files",16,[6]),
   ("fill",54,[13,18,24,31,33,36,40,41,50,53]),
   ("gate",8,[]),
   ("ledger",77,[2,8,9,10,13,14,15,26,43,51,55,57,62,63,65,66,67,70]),
   ("mask",11,[1,2,6,8,10]),
   ("octet",11,[0,1,3]),
   ("pair",20,[8,9]),
   ("search",53,[3,4,5,6,7,8,10,11,12,13,14,15,20,22,25,27,28,29,30,34,36,37,39,42,45,48,49,51,52]),
   ("tls",119,[6,8,9,10,11,13,17,21,24,27,30,33,36,39,42,45,48,52,54,56,58,70,73,74,77,78,81,82,
     85,86,87,89,91,93,95,96,98]),
   ("transfer",28,[]),
   ("workspace",80,[5,8,10,48,52,53,54,55,56,57,58,59,60,61,62,65,70,76,79])]

def main (args : List String) : IO Unit := do
  let [dir] := args | failed "inputs directory"
  controls
  let s := Arithmetic.method 6 3
  let mut rowCount := 0
  let mut baselineCount := 0
  let mut unresolvedCount := 0
  for (name,nRows,wanted) in expectedOpen do
    let raw ← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".json")
    let some (p,t,ids) := Generated.Recursive.Search.check raw.data.toList Generated.Recursive.Search.flat 2
      | failed s!"{name} generation"
    unless p.package == name && ids == (if name == "echo" then [10] else []) do failed "entry"
    let old := (pending p 6 t).map Prod.snd
    let left := (published t).zipIdx.filterMap fun (c,i) =>
      if s.solve p (Carriers.Live.weaken c) then none else some i
    unless (published t).length == nRows && left == wanted && left.all old.contains do
      failed s!"{name} changed public proof positions, open {left}"
    rowCount := rowCount + nRows
    baselineCount := baselineCount + nRows - old.length
    unresolvedCount := unresolvedCount + left.length
    IO.println s!"{name} solved {nRows - left.length} of {nRows}"
  unless rowCount == 847 && baselineCount == 79 do failed "baseline changed"
  IO.println s!"{expectedOpen.length} packages, {baselineCount} equation proofs retained, {rowCount - unresolvedCount} public claims solved and {unresolvedCount} open."
