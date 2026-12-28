import HostEchoLaunch

open Makoto.S1 Raw Full HostLive StaticFlow EchoParent
open EchoParent.Launch
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α := throw (IO.userError msg)

def main (paths : List String) : IO Unit := do
  let [file] := paths | bad "missing Echo bytes"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "program"
  let some (f,out) := Launch.inspect p | bad "worker launch"
  let some g := p.fns[14]? | bad "closure"
  let some h := p.fns[7]? | bad "service"
  let some d := h.locals[1]? | bad "mutex slot"
  let some e := f.locals[34]? | bad "counter slot"
  let some q := g.params[1]? | bad "parameter"
  let changes := [
    {p with fns := p.fns.set 7 {h with locals := h.locals.set 1 {d with ty := .Unit}}},
    {p with fns := p.fns.set 10 {f with locals := f.locals.set 34 {e with ty := .Unit}}},
    {p with fns := p.fns.set 14 {g with params := g.params.set 1 {q with localId := 2}}},
    {p with fns := p.fns.set 14 {g with mayDiverge := true}},
    {p with fns := p.fns.set 10 {f with effects := []}}]
  for edit in changes do
    if (Launch.inspect edit).isSome then bad "altered launch accepted"
  unless out.used == 1 && out.goals.isEmpty do bad "wrong spawn question count"
  let c := Worker.Joint.Single.cells
  for (fd,id) in [(0,0),(17,1),(9223372036854775807,18446744073709551615)] do
    let slots := c.cloned fd id
    let some a := HostSpawn.Decoded.request f slots 35 14 captures | bad "request"
    let actual := (EchoShared.values c.mu c.atom fd id).map HostSpawn.Decoded.project
    for callee in [g,h] do
      if (Calls.prepare p callee actual).isSome then bad "ordinary signature admitted"
      let view := ThreadQuestions.erase p callee
      let some opened := Calls.prepare p view actual | bad "worker projection"
      unless opened.locals[0]? == some (number fd .I64) && opened.locals[1]? == some Full.unit &&
          opened.locals[2]? == some Full.unit && opened.locals[3]? == some (number id .U64) do
        bad "typed projection"
    unless a.copies.length == 2 && (a.entry 4).isNone do bad "worker footprint"
  for (fd,id) in [(-1,-1),(9223372036854775808,1),(1,18446744073709551616)] do
    if (HostSpawn.Decoded.request f (c.cloned fd id) 35 14 captures).isSome then
      bad "out of range"
  IO.println "Echo launch: 2 workers, 3 boundaries, 6 erased entries, 6 ordinary refusals, 8 controls"
