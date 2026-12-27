import EchoShiftTyped

/-! Require both the signature and the postcondition used by the
    pointwise theorem. Exercise wrong limits and old/current accesses. -/
open Makoto.S1 Schema Raw Full Goal EchoShiftInput
set_option autoImplicit false
set_option maxRecDepth 4096

private def issue {α : Type} (msg : String) : IO α := throw (IO.userError msg)

def main (paths : List String) : IO Unit := do
  let [path] := paths | issue "expected echo.json"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless EchoShiftInput.verified bs do issue "shift certificate"
  let some p := EchoModel.decode bs | issue "canonical Core"
  let some f := p.fns[6]? | issue "shift"
  let some d := f.locals[0]? | issue "buffer"
  let changed := [{f with requires := []},{f with params := f.params.set 0 ⟨0,.Ref⟩},
    {f with locals := f.locals.set 0 {d with ty := .Slice (.Int .U16)}}]
  if changed.any (check p) then issue "shift input declaration"
  let [clause] := f.ensures | issue "postcondition"
  let .Forall [i] eq := clause.prop.kind | issue "quantifier"
  let some (low,high) := i.range | issue "range"
  let .Binary .Sub used k := high.kind | issue "limit"
  let .Binary .Eq lhs rhs := eq.kind | issue "comparison"
  let .SeqIndex cur j := lhs.kind | issue "destination"
  let .SeqIndex old offset := rhs.kind | issue "source"
  let .Binary .Add _ _ := offset.kind | issue "offset"
  let origin := fun a b => {i with range := some (a,b)}
  let post := fun binder l r => {f with ensures := [{clause with prop :=
    {clause.prop with kind := .Forall [binder] {eq with kind := .Binary .Eq l r}}}]}
  let source := fun buf idx => post i lhs {rhs with kind := .SeqIndex buf idx}
  let edits := [
    {f with ensures := []},{f with ret := .Bool},post {i with range := none} lhs rhs,
    post (origin {low with kind := .Int "1"} high) lhs rhs,
    post (origin low {high with kind := .Binary .Sub k used}) lhs rhs,
    post (origin low {high with kind := .Binary .Add used k}) lhs rhs,
    post i {lhs with kind := .SeqIndex old j} rhs,
    post i {lhs with kind := .SeqIndex cur offset} rhs,
    source cur offset,source old j,source old {offset with kind := .Binary .Add j used}]
  for (bad,index) in edits.zipIdx do
    if output bad then issue s!"accepted postcondition edit {index}"
  IO.println s!"Echo shift verified typed returned bytes, length and prefix. Rejected {changed.length} input and {edits.length} output declaration edits."
