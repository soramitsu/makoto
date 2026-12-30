import HostCellRelayScanVerdict

/-! Exercise the complete rank, the exact short bound, and each
    reason for refusal, including a missing ordinary continuation. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Mutex Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (inputsAt grant root)
open Constructor.Entry.Transcript (later)
open Relay.Entry.Socket
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo scan " ++ msg))

private def stream (first second tail : Int) : Race.Tape := fun i site =>
  inputsAt (if i == 0 then first else if i == 1 then second else tail) 3 site

private def bounds (p : Schema.Program) (f : Schema.Func) (s : Mutex.Chain)
    (first second tail : Int) : IO Unit := do
  let q := later (s.success grant) (stream first second tail)
  let some (xs,u,_) := decidePath p f q | bad "rank failed"
  let log := Relay.Entry.Suffix.seen root.budget p f xs q
  let (a,r)::_ := log | bad "no request"
  unless a.call.op == .accept && r.status == first && xs.length < fuel q do bad "observation"
  if (scan p f xs.length q).isSome then bad "short scan"
  let after := if 0 < first then second else tail
  unless (u.data.host.tape 0 a).val.status == after do bad "rank tail"
  for bound in [xs.length+1,fuel q+1] do
    let some (ys,v,result) := scan p f bound q | bad "missed answer"
    unless ys == xs && v.ctrl.ticks == u.ctrl.ticks &&
        (v.data.host.tape 0 a).val.status == after do bad "changed route"
    match result with
    | .grant x z =>
      unless x == first && 0 < first && log.length == 1 &&
        (z.data.host.tape 0 a).val.status == after do bad "grant"
    | .retry e y =>
      unless e == first && first < 0 && y == second && log.length == 2 do bad "retry"

private def rejectedCases (p : Schema.Program) (f : Schema.Func) (q : Mutex.Start) : IO Unit := do
  let busy := {q with data.host.calls.live.store.locals := []}
  if Mutex.Accept.vacant busy.data || (decidePath p f busy).isSome then bad "missing slots"
  let blocked := {q with ctrl.live.stack := []}
  if !Mutex.Accept.vacant blocked.data || endpoint blocked ||
      (proceed p f blocked).isSome || (decidePath p f blocked).isSome then bad "missing instruction"
  let spent := {q with ctrl.ticks := root.budget.steps}
  if !Mutex.Accept.vacant spent.data || !endpoint spent ||
      (classify p spent []).isSome || (decidePath p f spent).isSome then bad "unclassified stop"

def main (args : List String) : IO Unit := do
  let [file] := args | bad "expected reviewed Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "input"
  let some (s,_,_,_,_) := Mutex.Accept.inspect p | bad "entry"
  let some (f,_) := EchoParent.Launch.inspect p | bad "launcher"
  rejectedCases p f (s.success grant)
  for tail in [33,44] do
    bounds p f s 77 tail 55
    bounds p f s (-4095) 1 tail
    bounds p f s (-4095) (-1) tail
  IO.println "Echo scan checked 6 ranked paths, 12 sufficient bounds, 6 short scans and 3 refusal causes."
