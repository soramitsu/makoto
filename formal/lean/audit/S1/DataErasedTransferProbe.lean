import DataErasedTransfer
import ErasedPrinter

/-! Compare the ordinary goals with the production printer and exercise
    call laws with variable and compound arguments.
    The release probe supplies the actual declaration receipts. -/
open Makoto.S1 Schema Raw Full Goal Erased.Interleaved
set_option autoImplicit false
set_option maxRecDepth 8192

private def failed {α : Type} (s : String) : IO α := throw (IO.userError s)

private def check (a : String) (hint : Table.Transfer.Arguments)
    (cases : List (Int × Int)) : IO Unit := do
  let bytes := (← IO.FS.readBinFile a).data.toList
  let some (p,rows) := Table.assemble (Calls.sureWith true) bytes (fun _ => true) id 64
    | failed "whole program"
  let [some _] := p.lemmas.map (fun l => l.body) | failed "one lemma body"
  let laws := rows.flatMap fun row => row.2.filter (·.cls == .lemmaLaw)
  unless laws.length == 1 do failed "law count"
  if Table.SourceProof.derived p rows then failed "independent route changed"
  let usingMap := fun (f : Table.Transfer.Arguments) => Table.Transfer.discharged p (fun _ _ _ => f) rows
  unless usingMap hint do failed "specialized law"
  for f in [id,fun _ => 0,fun _ => 1,fun i => i + 2] do
    if usingMap (Table.Transfer.Actual.slot ∘ f) then failed "bad map"
  for (i,count) in [(5,3),(6,1)] do
    let some f := p.fns[i]? | failed "body"
    let some (_,gs) := (Table.SourceProof.regular rows)[i]? | failed "row"
    unless gs.length == count do failed "goal count"
    IO.println s!"function {i}"
    for line in erasedRows p f gs do IO.println line
  for (hi,lo) in cases do
    let inputs := [number hi .U32,number lo .U32]
    let .success a := Calls.enter p 5 inputs ⟨3,1⟩ 3 | failed "original run"
    let .success b := Calls.enter (Table.table p) 5 inputs ⟨3,1⟩ 3 | failed "projected run"
    unless a.value == number hi .U32 && a.value == b.value && a.state.ticks == 3 &&
        b.state.ticks == 3 do failed "wrong result"
    let .rejected .limit s k := Calls.enter p 5 inputs ⟨2,1⟩ 3 | failed "missing limit"
    let .rejected .limit t m := Calls.enter (Table.table p) 5 inputs ⟨2,1⟩ 3 | failed "projection limit"
    unless s == t && k == m do failed "changed limit"
def main (args : List String) : IO Unit := do
  let [a,b] := args | failed "expected two Core inputs"
  let some up := Table.Transfer.actual (.bin .add (.var (.free 1 (.Int .U32))) (.int 1))
    | failed "increment"
  let some down := Table.Transfer.actual (.bin .sub (.var (.free 0 (.Int .U32))) (.int 1))
    | failed "decrement"
  let slot := fun i => Table.Transfer.Actual.slot (if i == 0 then 1 else 0)
  check a slot [(1,0),(2,1),(9,3),(4294967295,4294967294)]
  check b (fun i => if i == 0 then up else down) [(3,0),(4,1),(9,3),(4294967295,4294967292)]
  for t in [Term.prop false,.bin .eq (.int 0) (.int 1),.var (.bound 0),
      .bin .add (.int 1) (.var (.bound 2)),.len (.cons (.var (.bound 1)) .nil),
      .neg (.app 0 (.cons (.var (.bound 2)) .nil))] do
    if (Table.Transfer.actual t).isSome then failed "invalid expression"
  for ty in [Ty.Bool,.Unit,.Slice (.Int .U8),.Option .MathInt] do
    let g := Obligation.mk none .lemmaLaw [⟨0,ty,.result⟩] [] (.prop true)
    if Table.Transfer.bindable (fun _ => up) g then failed "noninteger binder"
  IO.println ("8 caller goals, 2 transferred laws, 8 matched returns, 8 limits, " ++
    "8 rejected maps, 6 rejected expressions and 4 rejected carriers")
