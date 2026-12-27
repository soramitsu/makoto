import EchoModel

/-! Changing arithmetic can preserve the existence of a model while
    changing the actual functions. Check both decisions separately. -/
open Makoto.S1 Schema Raw Full Goal
set_option autoImplicit false
set_option maxRecDepth 8192

private def issue {α : Type} (msg : String) : IO α := throw (IO.userError msg)

def main (args : List String) : IO Unit := do
  let [path] := args | issue "expected echo.json"
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some p := EchoModel.decode bytes | issue "expected canonical Core"
  unless EchoModel.check p do issue "missing Echo model"
  let [decimal,port] := p.specFns | issue "definition table"
  let .If guard' base step := decimal.body.kind | issue "decimal branch"
  let .If long fallback next := step.kind | issue "length check"
  let .Binary .Add scaled digit := next.kind | issue "addition"
  let .Binary .Mul recCall factor := scaled.kind | issue "product"
  let .Binary .Sub byte offset := digit.kind | issue "offset"
  let .Binary .And rest cap := port.body.kind | issue "port range"
  let .Binary .Le value hi := cap.kind | issue "port bound"
  let .Binary .And digits low := rest.kind | issue "digit checks"
  let .Binary .And len all := digits.kind | issue "length"
  let .Forall binders both := all.kind | issue "digit quantifier"
  let dec := fun a b c =>
    let d := {decimal with body := {decimal.body with kind := .If guard' a {step with kind := .If long b c}}}
    {p with specFns := [d,port]}
  let valid := fun a b =>
    {p with specFns := [decimal,{port with body := {port.body with kind := .Binary .And a b}}]}
  let quantified := fun k =>
    {rest with kind := .Binary .And {digits with kind := .Binary .And len {all with kind := k}} low}
  let otherRadix := {scaled with kind := .Binary .Mul recCall {factor with kind := .Int "11"}}
  let otherOffset := {digit with kind := .Binary .Sub byte {offset with kind := .Int "47"}}
  let changes := [
    dec {base with kind := .Int "1"} fallback next,
    dec base {fallback with kind := .Int "1"} next,
    dec base fallback {next with kind := .Binary .Sub scaled digit},
    dec base fallback {next with kind := .Binary .Add otherRadix digit},
    dec base fallback {next with kind := .Binary .Add scaled otherOffset},
    valid rest {cap with kind := .Binary .Le value {hi with kind := .Int "65536"}},
    valid rest {cap with kind := .Binary .Lt value hi},
    valid {rest with kind := .Binary .Or digits low} cap,
    valid (quantified (.Exists binders both)) cap,
    valid (quantified (.Forall binders {both with kind := .Bool true})) cap]
  for (q,i) in changes.zipIdx do
    unless Countdown.recognized q do issue s!"lost model for edit {i}"
    if EchoModel.check q then issue s!"changed equation {i} admitted"
  IO.println s!"Echo definitions matched. {changes.length} changed equations still modeled and all refused."
