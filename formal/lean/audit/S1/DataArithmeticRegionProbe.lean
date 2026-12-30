import DataArithmeticRegionMethod
import DataCarrierSource
open Makoto.S1 Raw.Full Raw.Full.Goal Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192


private def reject {α : Type} (why : String) : IO α := throw (IO.userError why)

private def moveWrite : Term → Term
  | .bin .eq a (.set q b i v) => a.eq (.set q b (.bin .add i (.int 1)) v)
  | t => t

private def alterLast : Term → Option Term
  | .bin .and h (.bin .eq a (.int n)) => some (h.and (a.eq (.int (n+1))))
  | _ => none

def main (args : List String) : IO Unit := do
  let [dir] := args | reject "input directory"
  let raw ← IO.FS.readBinFile (dir ++ "/fill.json")
  let some (p,t,ids) := Carriers.Live.inspect raw.data.toList Generated.Recursive.Search.flat 2 64
    | reject "fill generation or domain"
  unless p.package == "fill" && ids.isEmpty && (published t).length == 54 do reject "unexpected rows"
  let prior := Arithmetic.ClosedTerms.method 6 3
  let current := Arithmetic.Regions.method 6 3
  let before := Carriers.Live.work prior p t
  let after := Carriers.Live.work current p t
  unless before.map Prod.snd == [13,18,24,33,36,40,41] && after.isEmpty do reject "positions"
  for (c,i) in before do
    let g := Receipts.dutyOf (Carriers.Live.weaken c)
    let solve := fun h => current.solve p (.obligation h)
    if solve {g with hyps := []} || solve {g with claim := .prop false} then
      reject s!"{i} accepted missing premises or false"
    if i ∈ [13,18] then
      let some changed := alterLast g.claim | reject "expected literal read"
      if solve {g with claim := changed} then reject s!"{i} accepted changed read"
    else
      let some w := Arithmetic.Regions.read g.claim | reject "expected interval"
      let captured := {w with lo := .var (.bound w.id)}
      if (Arithmetic.Regions.read captured.text).isSome then reject s!"{i} accepted bound capture"
    if i ∈ [33,36] then
      let moved := g.hyps.map moveWrite
      if moved == g.hyps || solve {g with hyps := moved} then reject s!"{i} accepted moved store"
    if i ∈ [40,41] then
      let fewer := g.hyps.filter fun h => match h with | .all .. => false | _ => true
      if solve {g with hyps := fewer} then reject s!"{i} accepted missing invariant"
  IO.println "fill 54/54. Seven new rows, 25 changed premise, read, store, scope or false checks passed."
