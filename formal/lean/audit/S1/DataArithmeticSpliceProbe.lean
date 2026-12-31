import DataArithmeticGuarded
open Makoto.S1 Raw.Full Raw.Full.Goal Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192

private def rejected {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def succeeds (vs : List Var) (hs : List Term) (t : Term) :=
  Arithmetic.Splicing.checkGoal 3 ⟨none,.assertion,vs,hs,t⟩

private def controls : IO Unit := do
  let byte := Schema.Ty.Int .U8
  let v : Var := ⟨0,byte,.result⟩
  let x := Term.var v.name
  let b : Term := .var (.free 1 .Bool)
  let a : Term := .var (.free 2 (.Slice byte))
  let w : Term := .var (.free 3 (.Slice byte))
  let zero := Term.int 0
  let one := Term.int 1
  let two := Term.int 2
  let max := Term.int 255
  let claim := Term.bin .lt x max
  let test := Term.bin .eq b (.test false (.bin .eq x max))
  let edges := [test,.bin .le x max]
  unless succeeds [v] (.bin .eq b Term.no :: edges) claim &&
      !succeeds [] (.bin .eq b Term.no :: edges) claim &&
      !succeeds [v] (.bin .eq b Term.yes :: edges) claim do rejected "typed exclusion"
  let original := Term.fill 3 (.int 7)
  let actual := Term.splice original one two w
  let outside (i : Term) := Term.bin .eq (.get byte actual i) (.int 7)
  let facts := [Term.bin .eq (.len w) (.bin .sub two one),.bin .le two (.len original)]
  let ends := Term.bin .and (outside zero) (outside two)
  unless succeeds [] facts ends && !succeeds [] facts (outside one) &&
      !succeeds [] [.bin .le two (.len original)] ends do rejected "write interval or length"
  let store := Term.set false a zero x
  let cell (i : Term) := Term.bin .eq (.get byte store i) x
  let size := [Term.bin .lt zero (.len a)]
  unless succeeds [] size (cell zero) && !succeeds [] [] (cell zero) &&
      !succeeds [] size (cell one) do rejected "index or store bound"

private def targets : List (String × Nat × List Nat) :=
  [("crypto",43,[12,16,26,27]),("files",16,[6]),("octet",11,[0,1,3]),("pair",20,[8,9])]

def main (args : List String) : IO Unit := do
  let [dir] := args | rejected "inputs directory"
  controls
  let initial := Arithmetic.method 6 3
  let next := Arithmetic.Splicing.method 6 3
  for (name,n,positions) in targets do
    let raw ← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".json")
    let some (p,t,ids) := Generated.Recursive.Search.check raw.data.toList Generated.Recursive.Search.flat 2
      | rejected s!"{name} generation"
    unless p.package == name && ids == [] && (published t).length == n do rejected "entry"
    let old := (published t).zipIdx.filterMap fun (c,i) =>
      if initial.solve p (Carriers.Live.weaken c) then none else some i
    unless old == positions do rejected s!"{name} changed baseline"
    let pendingRows := Carriers.Live.work next p t
    unless pendingRows.isEmpty do rejected s!"{name} open rows {pendingRows.map Prod.snd}"
    IO.println s!"{name} solved all {n} public claims, including positions {positions}."
