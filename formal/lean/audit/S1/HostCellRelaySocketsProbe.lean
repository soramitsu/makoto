import HostCellRelaySockets

/-! Exercise actual accept errors and changed successful descriptors.
    Verify the caller and closure agree, and replay both cutoffs in
    the full machine. No invented zero result is a valid observation. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Mutex Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (inputsAt grant root)
open Worker.Joint.Single (cells)
open Constructor.Entry.Transcript (later)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo socket " ++ msg))

private def stream (first second : Int) : Race.Tape := fun i site =>
  inputsAt (if i == 0 then first else if i == 1 then second else 55) 3 site

private def trial (p : Schema.Program) (f : Schema.Func) (s : Mutex.Chain)
    (first second : Int) : IO Unit := do
  let q := later (s.success grant) (stream first second)
  let some (xs,u,reply) := Relay.Entry.Socket.scan p f 64 q | bad s!"missing route {first} {second}"
  let log := Relay.Entry.Suffix.seen root.budget p f xs q
  let (site,x)::_ := log | bad "absent accept"
  unless site.call.op == .accept && x.status == first do bad "wrong response"
  if (Relay.Entry.Socket.classify p u [(site,{x with status := 0})]).isSome then bad "zero admitted"
  if (Relay.Entry.Socket.scan p f xs.length q).isSome then bad "short scan"
  match reply with
  | .grant socket z =>
    unless 0 < first && socket == first && xs.length == 26 && log.length == 1 &&
        (u.data.host.tape 0 site).val.status == second && z.ctrl.ticks == 62 do bad "changed fork"
    let some (child,w) := Relay.dispatch p f 4 (EchoParent.Launch.versions f)
        (EchoParent.Launch.input f) (cells.cloned first 0) 35 14 EchoParent.captures 7
        (Relay.echo cells first 0) root.budget z | bad "refused descriptor"
    unless (store child).locals[0]? == some (number first .I64) &&
        (store w).locals[0]? == some (number first .I64) &&
        (w.data.host.tape 0 site).val.status == second do bad "changed socket or tape"
    if (Relay.dispatch p f 4 (EchoParent.Launch.versions f)
        (EchoParent.Launch.input f) (cells.cloned first 0) 35 14 EchoParent.captures 7
        (Relay.echo cells (first+1) 0) root.budget z).isSome then bad "stale socket admitted"
  | .retry error next =>
    unless error == first && next == second && log.length == 2 &&
        (u.data.host.tape 0 site).val.status == 55 && u.ctrl.ticks == 64 do bad "changed retry"
    let endSite := if 0 < next then 46 else 32
    for o in [grant,fun _ => false] do
      let .rejected .limit atSite ticks := drive Raw.machine (generic o) p f root.budget
          (xs.length+1) q.ctrl q.data | bad "expected interpreter limit"
      unless atSite == endSite && ticks == 65 do bad "wrong retry limit"

def main (args : List String) : IO Unit := do
  let [file] := args | bad "expected reviewed Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "input"
  let some (s,_,_,_,_) := Mutex.Accept.inspect p | bad "entry"
  let some (f,_) := EchoParent.Launch.inspect p | bad "launcher"
  for x in [1,2,77,9223372036854775807] do trial p f s x 66
  for x in [-1,-2,-4095] do
    for y in [-4095,-1,1,9223372036854775807] do trial p f s x y
  IO.println "Echo accept checked 4 descriptor transfers, 12 retries, 24 interpreter limits and 16 short scans."
