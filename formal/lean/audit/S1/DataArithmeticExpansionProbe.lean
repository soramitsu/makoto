import DataArithmeticExpansion
import DataCarrierSource
open Makoto.S1 Raw.Full Raw.Full.Goal Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192


private def reject {α : Type} (why : String) : IO α := throw (IO.userError why)

private def expectedExpansion : List (String × Nat × List Nat) :=
  [("codec",52,[2,3,7,12,21,23,27,28,37,41,43,45,47]), ("mask",11,[1,2,6,8,10])]

private def change : Term → Term
  | .bin .eq a (.word .band w s x (.int k)) => a.eq (.word .band w s x (.int (k-1)))
  | .bin .eq a (.word .bor w s x y) => a.eq (.word .band w s x y)
  | .bin .eq a (.bin .div x (.int k)) => a.eq (.bin .div x (.int (k+1)))
  | t => t

def main (args : List String) : IO Unit := do
  let [dir] := args | reject "input directory"
  let s := Arithmetic.Expansion.method 6 3
  for (name,size,positions) in expectedExpansion do
    let raw ← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".json")
    let some (p,t,ids) := Carriers.Live.inspect raw.data.toList Generated.Recursive.Search.flat 2 64
      | reject s!"{name} generation or domain"
    unless p.package == name && ids.isEmpty && (published t).length == size do reject "layout"
    let before := Carriers.Live.work (Arithmetic.Instances.method 6 3) p t
    unless before.map Prod.snd == positions do reject s!"{name} changed baseline"
    unless (Carriers.Live.work s p t).isEmpty do reject s!"{name} not fully discharged"
    for (c,i) in before do
      let g := Receipts.dutyOf (Carriers.Live.weaken c)
      let solve := fun q h => s.solve q (.obligation h)
      if solve p {g with claim := .not g.claim} then reject s!"{name}[{i}] reversed polarity"
      if name == "mask" && i == 1 then
        if solve p {g with hyps := []} then reject "missing range"
        let .bin .eq (.word .bxor w s x _) y := g.claim | reject "expected exclusive-or"
        if solve p {g with claim := .bin .eq (.word .bxor w s x (.int 0)) y} then
          reject "changed right operand"
      else
        if solve {p with specFns := []} g then reject s!"{name}[{i}] missing definitions"
      if name == "codec" && i ∈ [27,28,37] then
        if solve p {g with hyps := g.hyps.map change} then reject s!"changed operation at {i}"
        if i == 37 then
          let onlyEq := g.hyps.filter fun h => match h with | .bin .eq .. => true | _ => false
          if solve p {g with hyps := onlyEq} then reject "missing half ranges"
    IO.println s!"{name} proved {positions}, true and false controls passed"
    (← IO.getStdout).flush
