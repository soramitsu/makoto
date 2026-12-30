import HostTaskClockDenyRenew

/-! A refused spawn publishes no worker. Charge conversion,
    failure accounting and the next copy separately. Check the
    parent at each boundary with fixed and renewed service. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo denial " ++ msg))

private def verify (m : Mutex.Machine) (s : Clock.Setup) (cut : Nat) : IO Unit := do
  let mut pool := s.before
  for ticks in [62,64,69,83] do
    let some after := execute m (.running pool) [(1,false)] | bad s!"disabled before {ticks}"
    if cut < ticks then
      let .fault .limit := after | bad s!"lost limit {cut} at {ticks}"
      return
    let .running t := after | bad s!"fault at {ticks}"
    let some (.live 10 u) := t.tasks.read 1 | bad "missing parent"
    unless t.tasks.next == 2 && (t.tasks.read 2).isNone && u.ctrl.ticks == ticks &&
        u.data.next == 2 do bad "worker publication or clock"
    if (execute m after [(2,true)]).isSome then bad "unissued worker"
    let count := if ticks < 69 then 0 else 1
    unless Tasks.Selection.readCell t 2 .atomic 3 == some (EchoCounter.word count) &&
        Tasks.Selection.readCell t 1 .mutex 2 == some (EchoLock.stats 0 0) do bad "accounting"
    if ticks == 83 then
      unless decide (Cycle.atCopy u = some Clock.retryStamp) do bad "next copy"
    pool := t

def main (args : List String) : IO Unit := do
  let [path] := args.filter (·.endsWith "echo.json") | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some (p,s,x) := Clock.delivery bs Clock.packet root.budget | bad "delivery"
  let some y := Clock.deny p Clock.packet s x | bad "denial path"
  unless y.reply.ctrl.ticks == 64 && y.after.ctrl.ticks == 69 && y.next.ctrl.ticks == 83 do
    bad "costs"
  if (Clock.deny p Clock.packet {s with count := EchoCounter.word 1} x).isSome then
    bad "changed initial counter"
  for n in [61,62,63,64,68,69,82,83,128] do
    verify (Clock.checkedMachine p (Entry.recap Clock.packet n) root.budget) s n
  for (minimum,slice) in [(57,5),(57,13),(57,14),(57,22),(82,5),(83,5)] do
    verify (Clock.renew p Clock.packet minimum slice root.budget) s (max minimum (69+slice))
  IO.println ("Echo denial checked 9 fixed clocks and 6 renewed services. Preserved 10 limits, " ++
    "reached 5 new copies without a worker and rejected a changed counter.")
