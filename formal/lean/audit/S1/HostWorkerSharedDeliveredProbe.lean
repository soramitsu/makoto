import HostWorkerSharedDelivered

/-! Read from the issued child's own tape. Compare both choices of
    scheduler order with the service reached by the decoded dispatch. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Mutex.Accept.Continuous.Duration
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo issued worker " ++ msg))

private def packet (status : Int) : HostBox.Request emptyObs :=
  {Clock.packet with tape := fun i site =>
    let response : Host.Reply := ⟨status,List.replicate 4096 90⟩
    if i == 4 then
      if admit : Host.Admitted emptyObs site.call site.initial response then ⟨response,admit⟩
      else Host.fallback emptyObs site.call site.initial
    else Clock.packet.tape i site}

private def issued (bs : List UInt8) (status : Int) (b : Raw.Budget) : IO Unit := do
  let a := packet status
  let some (p,s,d) := Clock.delivery bs a b | bad "delivery"
  let some x := Relay.Entry.Socket.descriptor s.launch | bad "descriptor"
  let q := SharedEntry.provisionedChild b d
  unless Mutex.Accept.Continuous.Duration.capture q == some (x,0) do bad "capture"
  for i in [1,2] do
    let lost := {q with aux := setSlot q.aux i none}
    if (SharedEntry.receive p b lost).isSome then bad "missing handle"
  let some (done,v) := SharedEntry.receive p b q | bad "first receive"
  let ticks := if done then 17 else 22
  unless done == decide (status ≤ 0) && v.ctrl.ticks == ticks &&
      (store v).locals[11]? == some (number status .I64) &&
      v.data.host.world.history.length == 5 do bad "first reply"
  if (SharedEntry.receive p ⟨ticks-1,b.depth⟩ q).isSome then bad "short receive"
  for n in [64,128] do
    let m := Clock.checkedMachine p (Constructor.Entry.recap a n) b
    for order in [[(1,false),(2,false)],[(2,false),(1,false)]] do
      let some (.running r) := execute m (.running s.before) ((1,true)::order) | bad "order"
      let some (.live 14 w) := r.tasks.read 2 | bad "missing worker"
      unless (store w).locals == (store d.service).locals &&
          w.ctrl.live.fid == 7 && w.ctrl.ticks == 1 &&
          w.data.host.world.history.length == 4 &&
          (SharedEntry.reply w x).status == status do bad "scheduled service"

def main (args : List String) : IO Unit := do
  let [path] := args.filter (·.endsWith "echo.json") | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some _ := SharedEntry.inspect bs | bad "program"
  for status in ([-1,0,1,4096] : List Int) do
    for b in ([⟨22,2⟩,⟨27,2⟩,⟨100,5⟩] : List Raw.Budget) do
      issued bs status b
  IO.println "Echo checked 12 issued children and 48 schedules, 24 missing handles and 12 short reads."
