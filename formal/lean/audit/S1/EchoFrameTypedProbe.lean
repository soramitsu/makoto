import EchoFrameTyped

/-! Bind the typed theorem to decoded Core. Mutate the signature and
    each postcondition independently of the ordered row checker. -/
open Makoto.S1 Schema Raw Full Goal EchoFrameInput
set_option autoImplicit false
set_option maxRecDepth 8192

private def issue {α : Type} (msg : String) : IO α := throw (IO.userError msg)

def main (paths : List String) : IO Unit := do
  let [path] := paths | issue "expected echo.json"
  let bytes := (← IO.FS.readBinFile path).data.toList
  unless EchoFrameInput.verified bytes && EchoRows.Frame.allRows.length == 33 do
    issue "typed frame certificate"
  let some p := EchoModel.decode bytes | issue "canonical Core"
  let some f := p.fns[20]? | issue "missing frame"
  let data::limit::_ := f.locals | issue "missing parameters"
  let edits : List Func := [
    {f with requires := f.ensures},{f with params := f.params.set 0 ⟨0,.RefMut⟩},
    {f with params := f.params.set 1 ⟨1,.Ref⟩},
    {f with locals := f.locals.set 0 {data with ty := .Slice (.Int .U16)}},
    {f with locals := f.locals.set 1 {limit with ty := .Int .U64}},
    {f with ret := .Int .U64},{f with mayDiverge := true},{f with body := none}]
  for (bad,i) in edits.zipIdx do
    if EchoFrameInput.check p bad then issue s!"accepted signature edit {i}"
  let [a,b,c,d,e,h] := f.ensures | issue "missing postcondition"
  let .Binary .Implies assumptionTerm equality := e.prop.kind | issue "delimiter guard"
  let .Binary .Eq last lit := equality.kind | issue "delimiter comparison"
  let .Forall [j] first := h.prop.kind | issue "earliest LF"
  let some (lo,hi) := j.range | issue "quantifier range"
  let ending := fun (target : Spec) =>
    let test := {equality with kind := .Binary .Eq last target}
    {e with prop := {e.prop with kind := .Binary .Implies assumptionTerm test}}
  let prior := fun (binder : Binder) => {h with prop := {h.prop with kind := .Forall [binder] first}}
  let changes := [
    [a,b,c,d,e],[b,a,c,d,e,h],[a,b,c,d,e,{h with origin := .Inline}],
    [a,b,c,d,ending {lit with kind := .Int "13"},h],
    [a,b,c,d,e,prior {j with range := none}],
    [a,b,c,d,e,prior {j with range := some ({lo with kind := .Int "1"},hi)}],
    [a,b,c,d,e,prior {j with range := some (hi,lo)}]]
  for (bad,i) in changes.zipIdx do
    if EchoFrameInput.contract bad then issue s!"accepted postcondition edit {i}"
  for (cl,i) in f.ensures.zipIdx do
    if EchoFrameInput.contract (f.ensures.set i {cl with prop := {cl.prop with kind := .Bool true}}) then
      issue s!"accepted tautological replacement {i}"
  let count := changes.length + f.ensures.length
  IO.println s!"Echo frame verified exact result and preserved input. Rejected {edits.length} signature and {count} postcondition edits."
