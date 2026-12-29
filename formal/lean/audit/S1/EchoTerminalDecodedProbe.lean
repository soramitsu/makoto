import EchoTerminalCheck

/-! Bind all checks to the same canonical bytes and exercise the concrete
    one-connection starting state and failure controls. -/
open Makoto.S1 Schema Raw Full Goal HostLive StaticFlow Worker Worker.Joint
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (why : String) : IO α := throw (IO.userError ("Echo terminal " ++ why))

def main (args : List String) : IO Unit := do
  let [path] := args | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless Single.complete bs do bad "combined check"
  if Single.complete (bs ++ [32]) then bad "unexpected trailing byte"
  let some p := EchoReceive.decode bs | bad "decode"
  let some f := p.fns[10]? | bad "parent"
  let some g := p.fns[7]? | bad "worker"
  let some body := f.body | bad "missing listener body"
  let some ret := body[27]? | bad "parent return"
  let edit := {f with body := some (body.set 27 ⟨.Break 0,ret.site,ret.span⟩)}
  if Listener.accepts p edit then bad "altered parent return"
  if Turn.recognize {p with fns := p.fns.set 7 {g with body := none}} then bad "missing worker"
  let some detach := p.fns[36]? | bad "detach"
  if EchoDetach.check {p with fns := p.fns.set 36 {detach with intrinsic := none}} then
    bad "changed detach"
  let s := Single.accepted 11 17
  let .ok up := EchoCounter.Accepted.tick f s | bad "accepted socket count"
  unless up.locals[22]? == some (number 1 .U64) && up.locals[27]? == some (number 17 .I64) &&
      up.locals[5]? == some (number 11 .I64) && available up 44 do bad "updated slots"
  let r := Single.pool 17
  let some (.live 10 parent) := r.tasks.read 1 | bad "parent slot"
  let some a := EchoSpawn.prepare p parent.snapshot Single.cells.counterTag | bad "spawn"
  let some frames := handoff p (HostSpawn.worker (EchoSpawn.request parent.snapshot a)) |
    bad "worker handoff"
  unless frames.grants.cells.length == 2 && r.tasks.next == 2 && r.cells.next == 3 do
    bad "projected rights"
  IO.println "Echo decoded terminal: capacity=1 listener=11 socket=17 cells=2 controls=4"
