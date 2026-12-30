import HostTaskRetryPayment
import HostTaskClockRenew

/-! Exercise the listener from the caller through the first fork.
    Keep both answers, real clock failures and a malformed parent. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open HostReserve.VC.Package.Echo.Parent (root grant emptyObs inputsAt)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo service " ++ msg))

private def check (p : Schema.Program) (errors : List Int) (fd : Int) : IO Unit := do
  let k := errors.length
  let replies : Machine.Tape emptyObs := fun i site =>
    inputsAt (if i < 3 then 1 else errors[i-3]?.getD fd) i site
  let a := HostReserve.VC.actual root grant replies
  let b := Entry.recap a 38
  let .handoff q := Entry.Dispatch.start p b | bad "handoff"
  let base := Clock.renew p a 57 13 root.budget
  let run := fun floor slice => machine p b.budget b.oracle
    (Listener.listener p 3 floor slice (Clock.renew p a floor slice root.budget))
  let m := run 57 13
  let some (.running pair) := execute m (Tasks.initial 10 q) (List.replicate 6 (1,false))
    | bad "setup"
  let some (.live 10 v) := pair.tasks.read 1 | bad "parent"
  unless v.ctrl.ticks == 38 && v.data.next == 2 && pair.cells.next == 3 do bad "pair"
  let read := Listener.sample p 3
  let some (xs,u) := Listener.attempts read k v | bad "missed error"
  unless xs == errors && (Listener.attempts read (k+1) v).isNone do bad "retry count"
  let some (false,w,socket) := read u | bad "missed success"
  unless socket == fd && w.ctrl.ticks == 57+10*k && w.data.host.world.history.length == 4+k &&
      w.data.next == 2 && Mutex.Accept.sharedCopy w && (read w).isNone do bad "grant"
  let changed := {v with ctrl := {v.ctrl with ticks := 39}}
  unless (read changed).isNone do bad "unexpected position"
  let some first@(.running r) := execute m (.running pair) (List.replicate (k+1) (1,false))
    | bad "selection"
  let some (.live 10 z) := r.tasks.read 1 | bad "listener"
  unless z.ctrl.ticks == 57+10*k && r.tasks.next == 2 &&
    Relay.Entry.Socket.descriptor z == some fd &&
    Tasks.Selection.readCell r 1 .mutex 2 == some (EchoLock.stats 0 0) &&
    Tasks.Selection.readCell r 2 .atomic 3 == some (EchoCounter.word 0) do bad "selection result"
  if k > 0 then
    let .fault .invalid := base.dispatch v | bad "unsupported negative control"
    let .fault .limit := (run 53 1).dispatch v | bad "short retry"
    let .fault .limit := (run 57 12).dispatch u | bad "short grant"
    let some (stamp,_,_) := Cycle.launch p ⟨57+10*k+5,3⟩ w | bad "copy"
    unless stamp.prior == 0 && stamp.denied == 0 && stamp.retries == k do bad "clock"
  for yes in [true,false] do
    let some (.fault .limit) := execute (run 57 4) first [(1,yes)] | bad "short fork"
    let some (.running t) := execute m first [(1,yes)] | bad "fork"
    let some (.live 10 parent) := t.tasks.read 1 | bad "continuation"
    unless parent.ctrl.ticks == 62+10*k && t.tasks.next == (if yes then 3 else 2) do bad "spawn"
    if yes then
      let some (.live 14 child) := t.tasks.read 2 | bad "missing worker"
      unless child.ctrl.ticks == 0 &&
        (store child).locals[0]? == some (number fd .I64) do bad "capture"
    else if (t.tasks.read 2).isSome then bad "invented worker"
    let some (.running after) := execute m (.running t) [(1,false)] | bad "conversion"
    let some (.live 10 done) := after.tasks.read 1 | bad "lost parent"
    if k == 0 then
      unless done.ctrl.ticks == 64 do bad "initial conversion"
    else
      unless done.ctrl.ticks == 66+10*k && place machine done.ctrl.live.stack ==
        (if yes then 32 else 61) do bad "conversion and detach"

def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,_,_) := Raw.Retry.recognize bs | bad "wrong release"
  check p [] 1
  check p [-1] 72
  check p [-2,-4095] 9223372036854775807
  check p [-4095,-2,-1] 19
  check p (List.replicate 9 (-1)) 2
  IO.println ("Echo consumed 0, 1, 2, 3 and 9 negative accepts before 5 grants. " ++
    "Checked 10 forks, 10 conversions, 18 short clocks and 5 changed entries.")
