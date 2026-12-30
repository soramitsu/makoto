import DataCarrierRelease

open Makoto.S1 Raw.Full.Goal
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
set_option autoImplicit false
set_option maxRecDepth 8192

private def inputNames := ["codec","crypto","divrem","echo","files","fill","gate","ledger","mask","octet",
    "pair","search","tls","transfer","workspace"]

private def failed {α : Type} (why : String) : IO α := throw (IO.userError why)

private def collision (p : Schema.Program) : IO Unit := do
  let seq : Var := ⟨0,.Seq (.Int .U8),.result⟩
  let sl : Var := ⟨0,.Slice (.Int .U8),.result⟩
  let extra : Var := ⟨1,.Seq (.Int .U8),.result⟩
  let vars := [seq,sl,extra]
  let g := Carriers.refutation vars
  unless Carriers.accepted p 64 vars && (Carriers.relax g).binders == [sl] do
    failed "wrong solver binders"
  let ρ := Carriers.Live.replaceLists (Carriers.valuation p 64)
    (fun x => if x == seq.name then [.int 2] else [.int 1,.int 3])
  let .node .list [.node (.int 2) []] := ρ seq.name | failed "first list"
  let .node .list [.node (.int 1) [],.node (.int 3) []] := ρ extra.name | failed "second list"
  let .node .list [] := ρ sl.name | failed "slice overwritten"

def main (args : List String) : IO Unit := do
  let [dir] := args | failed "inputs directory"
  let s := Carriers.Live.equations 6
  let mut publicCount := 0
  let mut internalCount := 0
  let mut solvedCount := 0
  let mut sequences := 0
  let mut solvedSequences := 0
  for name in inputNames do
    let raw ← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".json")
    let some (p,t,ids) := Carriers.Live.inspect raw.data.toList Generated.Recursive.Search.flat 2 64
      | failed s!"{name} generation or domain"
    collision p
    unless p.package == name && ids == (if name == "echo" then [10] else []) do failed "entry"
    let all := Carriers.rows t
    publicCount := publicCount + (published t).length
    internalCount := internalCount + (Discharged.extra t).length
    let left := (Carriers.Live.work s p t).map Prod.snd
    for (c,i) in all.zipIdx do
      let direct := s.solve p (Carriers.Live.weaken c)
      if left.contains i == direct || direct != s.solve p c then failed "original position"
      if direct then solvedCount := solvedCount + 1
      if (Carriers.variables c).any (!Carriers.regular ·) then
        sequences := sequences + 1
        if direct then solvedSequences := solvedSequences + 1
      let bad := Carriers.refutation (Carriers.variables c)
      if s.solve p (Carriers.Live.weaken (.obligation bad)) then failed "false row"
  unless publicCount == 847 && internalCount == 5 && solvedCount == 79 &&
      sequences == 13 && solvedSequences == 4 do failed "changed inventory"
  IO.println "All 852 domains inhabited. Four of 79 direct proofs used sequence binders."
  IO.println "Rejected 852 false rows and preserved same-index slice values."
