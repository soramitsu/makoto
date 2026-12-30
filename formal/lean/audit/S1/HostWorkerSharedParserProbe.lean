import HostWorkerSharedParserDelivery

/-! Compare the delivered parser with the tested first newline
    position and clock. The worker must retain the next unread reply,
    both handles and its closure. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (emptyObs root)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Mutex.Accept
open Mutex.Accept.Continuous.Duration
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo parsed worker " ++ msg))

private def response (n newline : Nat) (i : Nat) (site : HostLive.Site) :
    {r : Host.Reply // Host.Admitted emptyObs site.call site.initial r} :=
  let bytes := List.replicate (newline-1) 70 ++ [10] ++ List.replicate (4096-newline) 90
  let reply : Host.Reply := if i == 0 then ⟨n,bytes⟩ else ⟨-2,List.replicate 4096 0⟩
  if ok : Host.Admitted emptyObs site.call site.initial reply then ⟨reply,ok⟩
  else Host.fallback emptyObs site.call site.initial

private def trial (p : Schema.Program) (q : Mutex.Start) (n lf tick history : Nat) : IO Unit := do
  let some s := SharedEntry.parse p root.budget q | bad "parser call"
  let some f := p.fns[20]? | bad "frame"
  let now := s.active
  if (Parser.run p f 1 now.ctrl now.data.host).isSome then bad "short run"
  let some verdict := Parser.execute p s | bad "no result"
  match verdict with
  | .limit c m =>
    unless c.ticks == tick && tick == 64 && spent Raw.machine root.budget c &&
        c.saved.length == 2 && m.calls.saved.length == 2 && m.world.history.length == history do
      bad "wrong limit"
    let .fault .limit := Parser.action p s | bad "hidden limit"
  | .returned c _ =>
    let .next v := Parser.action p s | bad "lost caller"
    let some (.shared (.mutex 1)) := v.aux 1 | bad "mutex"
    let some (.shared (.atomic 2)) := v.aux 2 | bad "counter"
    let expected := if lf ≤ n then lf else 0
    unless c.ticks == tick && tick < 64 && v.ctrl.ticks == tick && v.ctrl.live.fid == 7 &&
        v.data.host.calls.live.fid == 7 && v.data.host.calls.room == 1 &&
        v.data.host.world.history.length == history && v.data.next == now.data.next &&
        v.data.stock == now.data.stock && (store v).locals[22]? == some (number expected .Usize) &&
        (store v).locals[1]? == some Full.empty && (store v).locals[2]? == some Full.empty do
      bad "wrong return"
    let some (fd,_) := Mutex.Accept.Continuous.Duration.capture q | bad "socket"
    unless (SharedEntry.reply v fd).status == -2 do bad "extra host reply"

def main (args : List String) : IO Unit := do
  let [file] := args.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := SharedEntry.inspect bs | bad "source"
  unless EchoFrameInput.verified bs && Parser.check p && SharedEntry.frameChecked p do bad "frame"
  let some (f,_) := EchoParent.Launch.inspect p | bad "parent"
  for (n,lf,tick) in [(1,1,41),(1,2,50),(2,2,54),(2,3,63),(3,3,64),(4096,2,54),(4096,4096,64)] do
    let packet := {Clock.packet with tape := fun i site =>
      if i < 4 then (Clock.packet.tape i site) else response n lf (i-4) site}
    let some (_,_,d) := Clock.delivery bs packet root.budget | bad "delivery"
    trial p (SharedEntry.provisionedChild root.budget d) n lf tick 5
    let z := SharedEntry.seed f (response n lf)
    let some q := Child.spawn p root.budget z SharedEntry.duo 9223372036854775807 1 | bad "spawn"
    trial p q n lf tick 1
  IO.println "Echo parser checked seven deliveries and seven waiter captures, ten returns, four clock limits and fourteen short runs."
