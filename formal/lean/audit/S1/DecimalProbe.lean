import DataCountdown
import DataBytes

/-! Check the countdown decision on the canonical Echo Core. Each edit
    starts from the decoded declaration, retaining the other function
    and the original recursive context. -/
open Makoto.S1 Schema Raw Full Goal
set_option autoImplicit false
set_option maxRecDepth 8192

private def issue {α : Type} (s : String) : IO α := throw (IO.userError s)

private def test (p : Program) : IO Unit := do
  let [decimal,port] := p.specFns | issue "expected two definitions"
  unless p.package == "echo" && decimal.name.modName == "echo" && decimal.name.name == "decimal" &&
      port.name.modName == "echo" && port.name.name == "valid_port" &&
      decimal.recursive && !port.recursive && decimal.params == [0,1] && port.params == [0] do
    issue "wrong declaration inventory"
  unless Countdown.recognized p do issue "refused original definitions"
  let .If test base step := decimal.body.kind | issue "decimal branch"
  let .Binary .Le slot zero := test.kind | issue "decimal guard"
  let .Local 1 := slot.kind | issue "guard slot"
  let .Int "0" := zero.kind | issue "guard limit"
  let .If long fallback next := step.kind | issue "length check"
  let .Binary .Add scaled digit := next.kind | issue "decimal addition"
  let .Binary .Mul recCall ten := scaled.kind | issue "decimal multiplication"
  let .Call 0 [bytes,decrement] := recCall.kind | issue "recursive arguments"
  let .Binary .Sub counter one := decrement.kind | issue "decrement"
  let .Local 1 := counter.kind | issue "counter slot"
  let .Int "1" := one.kind | issue "decrement constant"
  let .Binary .And other _ := port.body.kind | issue "valid_port conjunction"

  let replace := fun (f : SpecFn) => {p with specFns := [f,port]}
  let body := fun g b s => replace {decimal with body := {decimal.body with kind := .If g b s}}
  let guarded := fun op x y => body {test with kind := .Binary op x y} base step
  let sum := fun op x =>
    body test base {step with kind := .If long fallback {next with kind := .Binary op x digit}}
  let applyTo := fun call => sum .Add {scaled with kind := .Binary .Mul call ten}
  let delta := fun op x y =>
    applyTo {recCall with kind := .Call 0 [bytes,{decrement with kind := .Binary op x y}]}
  let inner : Spec := {test with kind := .Binary .Le recCall base}
  let nested := {bytes with kind := .If inner bytes bytes}
  let self := {port.body with kind := .Call 1 [bytes]}
  let loop := {port with body := {port.body with kind := .Binary .And other self}}
  let later := {step with kind := .If {test with kind := .Call 1 [bytes]} fallback next}

  unless Countdown.recognized (sum .Sub scaled) do issue "arithmetic change refused"
  let acyclic := replace {decimal with body := base, recursive := false, decreases := []}
  unless Countdown.recognized acyclic do issue "earlier-only definitions refused"
  let bad := [
    ("guard operator",guarded .Ge slot zero),
    ("guard slot",guarded .Le {slot with kind := .Local 0} zero),
    ("guard constant",guarded .Le slot {zero with kind := .Int "1"}),
    ("decrement operator",delta .Add counter one),
    ("decrement slot",delta .Sub {counter with kind := .Local 0} one),
    ("decrement constant",delta .Sub counter {one with kind := .Int "0"}),
    ("recursive arity",applyTo {recCall with kind := .Call 0 [decrement]}),
    ("nested self call",applyTo {recCall with kind := .Call 0 [nested,decrement]}),
    ("later definition",body test base later),
    ("recursive base",body test recCall step),
    ("recursive call type",applyTo {recCall with ty := .Bool}),
    ("return type",replace {decimal with ret := .Bool}),
    ("parameter order",replace {decimal with params := [1,0]}),
    ("valid_port self call",{p with specFns := [decimal,loop]})]
  for (label,changed) in bad do
    if Countdown.recognized changed then issue ("accepted " ++ label)
  IO.println s!"Echo decimal and valid_port recognized. Changed arithmetic and acyclic table accepted. {bad.length} edits refused."

def main (args : List String) : IO Unit := do
  let [path] := args | issue "expected echo.json"
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some tree := jsonAt (bytes.length+1) bytes | issue "Core JSON"
  unless Windows.CoreBytes.encode (bytes.length+1) tree == some (packQuick bytes) do
    issue "noncanonical Core"
  let some p := Schema.decode tree | issue "Core"
  test p
