import HostWorkerSharedFrameDelivered

/-! The first positive receive lends exactly its reported prefix
    to the parser. Inspect caller frames, saved handles, argument
    bytes and clocks using the issued worker's own reply. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Mutex.Accept.Continuous.Duration
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo worker frame " ++ msg))

private def inspect (p : Schema.Program) (q : Mutex.Start) (b : Raw.Budget)
    (status : Int) (history : Nat) : IO Unit := do
  let outcome := SharedEntry.parse p b q
  if status ≤ 0 || b.steps < 27 || b.depth < 3 then
    if outcome.isSome then bad "unexpected parser call"
    return
  let some susp := outcome | bad "missing parser call"
  let v := susp.active
  let [waiter,caller] := v.data.host.calls.saved | bad "two callers"
  let some (.shared (.mutex 1)) := susp.saved 1 | bad "mutex"
  let some (.shared (.atomic 2)) := susp.saved 2 | bad "atomic"
  let expected := EchoParse.input (List.replicate status.toNat 90)
  unless v.ctrl.live.fid == 20 && v.ctrl.ticks == 27 && v.ctrl.saved.length == 2 &&
      waiter.fid == 7 && caller.fid == 14 && v.data.host.calls.room+3 == b.depth &&
      (v.aux 1).isNone && (v.aux 2).isNone && v.data.host.calls.live.views == [0] &&
      v.data.host.world.history.length == history && v.data.host.calls.live.dst == some 22 &&
      (store v).locals[0]? == some expected &&
      (store v).locals[1]? == some (number 4096 .Usize) &&
      Raw.Full.view waiter.store EchoFrameCall.loan true == some expected do bad "parser loan"
  for i in [1,2] do
    if (SharedEntry.parse p b {q with aux := setSlot q.aux i none}).isSome then bad "missing handle"

private def tape (status : Int) : HostLive.Machine.Tape emptyObs := fun i site =>
  let response : Host.Reply := ⟨status,List.replicate 4096 90⟩
  if i == 0 then
    if ok : Host.Admitted emptyObs site.call site.initial response then ⟨response,ok⟩
    else Host.fallback emptyObs site.call site.initial
  else Host.fallback emptyObs site.call site.initial

def main (args : List String) : IO Unit := do
  let [file] := args.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := SharedEntry.inspect bs | bad "program"
  unless SharedEntry.frameChecked p do bad "frame declaration"
  let some (f,_) := EchoParent.Launch.inspect p | bad "parent"
  for status in ([-1,0,1,253,4096] : List Int) do
    for b in ([⟨27,3⟩,⟨100,5⟩] : List Raw.Budget) do
      let a := {Clock.packet with tape := fun i site =>
          if i == 4 then (tape status 0 site) else Clock.packet.tape i site}
      let some (_,_,d) := Clock.delivery bs a b | bad "delivery"
      inspect p (SharedEntry.provisionedChild b d) b status 5
  for b in ([⟨22,3⟩,⟨23,3⟩,⟨24,3⟩,⟨25,3⟩,⟨26,3⟩,⟨27,2⟩,⟨27,3⟩] : List Raw.Budget) do
    for waiter in ([0,1] : List Int) do
      let z := SharedEntry.seed f (tape 253)
      let some q := Child.spawn p b z SharedEntry.duo 9223372036854775807 waiter | bad "spawn"
      inspect p q b 253 1
  IO.println "Echo parser checked 10 deliveries, 8 loans, 10 short clocks, 2 depth cuts and 16 missing handles."
