import HostMixedShutdownDecode

/-! Exercise the shutdown source decoder on the actual Echo parent.
    Mutate each loop operation and the threshold operand separately. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo shutdown " ++ msg))

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  let some f := p.fns[10]? | bad "parent"
  let some body := f.body | bad "body"
  unless Source.check p do bad "source"
  let changed := fun entry => Source.check {p with fns := p.fns.set 10 entry}
  for i in [45,46,47,48,49] do
    let some slot := f.locals[i]? | bad "slot"
    if changed {f with locals := f.locals.set i {slot with ty := .Int .U16}} then
      bad s!"accepted edited slot {i}"
  let some stmt := body[24]? | bad "loop"
  let .While head guard inv dec ops bound := stmt.kind | bad "while"
  let edited := fun block =>
    let loop := {stmt with kind := .While head guard inv dec block bound}
    changed {f with body := some (body.set 24 loop)}
  for i in [:5] do
    let some op := ops[i]? | bad "instruction"
    if edited (ops.set i {op with site := 0}) then bad s!"accepted changed wait site {i}"
  let some test := ops[1]? | bad "threshold"
  if edited (ops.set 1 {test with kind := .Let 47 (.Binary .Ge (.Copy 46) (.Copy 3))}) then
    bad "accepted limit in place of count"
  for i in [22,23,25,26,27] do
    let some op := body[i]? | bad "statement"
    if changed {f with body := some (body.set i {op with site := 0})} then
      bad s!"accepted changed parent site {i}"
  IO.println "Echo shutdown decoded parent 10 and rejected 16 edits to its wait loop, close, slots, drops and return."
