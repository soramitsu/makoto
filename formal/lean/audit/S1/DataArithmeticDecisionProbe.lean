import DataArithmeticDecision
open Makoto.S1 Raw.Full Raw.Full.Goal Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192

private def reject {α : Type} (why : String) : IO α := throw (IO.userError why)

private def accepts (hs : List Term) (t : Term) :=
  Arithmetic.Bands.solve 3 ⟨none,.assertion,[],hs,t⟩

private def controls : IO Unit := do
  let x : Term := .var (.free 0 .MathInt)
  let y : Term := .var (.free 1 .MathInt)
  let flag : Term := .var (.free 2 .Bool)
  let lo := Term.int 0
  let hi := Term.int 10
  let outside := Term.int (-1)
  let window := Term.bin .and (.bin .ge y lo) (.bin .le y hi)
  let yes := Term.bin .eq flag Term.yes
  let no := Term.bin .eq flag Term.no
  let choice := Term.bin .or yes no
  let branch (k : Term) := Term.bin .imp yes
    (.bin .or (.bin .and (.bin .le lo y) (.bin .le y hi)) (.bin .eq y k))
  let fallback := Term.bin .imp no (.bin .eq y hi)
  unless accepts [choice,branch hi,fallback] window &&
      !accepts [choice,branch outside,fallback] window &&
      !accepts [choice,branch hi] window do reject "unchecked arm"
  let special := Term.bin .iff (.bin .eq y lo) (.bin .eq x outside)
  let failed := Term.bin .and (.bin .ne x outside) (.bin .or (.bin .le x lo) (.bin .gt x hi))
  let error := Term.bin .imp failed (.bin .eq y hi)
  let matching := Term.bin .imp (.bin .and (.bin .lt lo x) (.bin .le x hi)) (.bin .eq y x)
  unless accepts [special,error,matching] window && !accepts [error,matching] window &&
      !accepts [special,error] window && !accepts [special,matching] window do
    reject "incomplete partition"
  let eq := Term.bin .eq x lo
  let bit := Term.bin .eq flag (.test true eq)
  let iffGoal := Term.bin .iff (.bin .eq lo hi) eq
  unless accepts [bit,no] iffGoal && !accepts [bit,yes] iffGoal do reject "test polarity"

def main (args : List String) : IO Unit := do
  let [dir] := args | reject "inputs directory"
  controls
  let raw ← IO.FS.readBinFile (dir ++ "/tls.json")
  let some (p,t,ids) := Generated.Recursive.Search.check raw.data.toList Generated.Recursive.Search.flat 2
    | reject "generation"
  unless p.package == "tls" && ids == [] && (published t).length == 119 do reject "entry"
  let next := Arithmetic.Bands.refined 6 3
  let left := Carriers.Live.work next p t
  unless left.isEmpty do reject s!"remaining TLS positions {left.map Prod.snd}"
  for i in [6,8,11,13,30,48] do
    let some c := (published t)[i]? | reject "missing position"
    let goal := Carriers.Live.weaken c
    unless Arithmetic.Bands.solve 3 (Receipts.dutyOf goal) do reject s!"declined TLS position {i}"
  IO.println "All 119 regenerated TLS claims and internal laws discharged. Rejected changed guards."
