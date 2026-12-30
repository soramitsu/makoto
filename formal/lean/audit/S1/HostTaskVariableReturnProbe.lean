import HostTaskVariableRelease
import HostMixedSoloAll

/-! Run repeated grants and refusals against the actual registry.
    Cover a full shutdown and the wait for a live child. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Ceiling
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo replay " ++ msg))

private abbrev obs := emptyObs
private def settings (port limit : String) (fd : Int) : Machine.Tape obs := fun n site =>
  let xs := (if n == 0 then port else limit).toUTF8.data.toList
  let r : Host.Reply := if n < 2 then ⟨xs.length,xs.map UInt8.toFin ++ List.replicate (8-xs.length) (0 : Fin 256)⟩ else if site.call.op == .netClose then ⟨-1,[]⟩ else ⟨fd,[]⟩
  if ok : Host.Admitted obs site.call site.initial r then ⟨r,ok⟩
  else Host.fallback obs site.call site.initial

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let worker : Budget := ⟨107,4⟩
  let mut offers := 0
  let mut denied := 0
  for (port,limit,plan,site,tick) in [("","",[true,false,true,false],32,140),
      ("","1",[false],71,132),("","2",[false,false],71,159),
      ("7171","2",[false,true],72,252),("12q","01234",[true,false],32,278)] do
    let rs := settings port limit 1
    let a := HostReserve.VC.actual (budgets root 400 400) grant rs
    let mut picks := List.replicate (if limit.isEmpty then 6 else 7) (1,false)
    for choice in plan do
      offers := offers + 1
      picks := picks ++ [(1,false),(1,choice),(1,false)]
      if !choice then
        denied := denied + 1
        picks := picks ++ [(1,false),(1,false)]
    if site != 32 then picks := picks ++ List.replicate 3 (1,false)
    let some (p,_,r) := Listener.Configured.replay bs a 57 20 worker picks | bad "trace"
    let m := Listener.Configured.activeAt p a 57 20 worker
    let some (.live 10 u) := r.tasks.read 1 | bad "missing parent"
    let refusals := plan.count false
    unless place machine u.ctrl.live.stack == site && u.ctrl.ticks == tick &&
        r.tasks.next == 2 + plan.count true && u.data.next == 2 &&
        Tasks.Selection.readCell r 2 .atomic 3 == some (EchoCounter.word refusals) &&
        u.data.host.world.history.length == 3 + plan.length + refusals + (if site == 32 then 0 else 1)
      do bad s!"result {site} {tick} {u.ctrl.ticks} {u.data.host.world.history.length}"
    unless (Listener.Configured.turns m [(r.tasks.next,false)] r).isNone do bad "absent task"
    if site == 71 then
      unless Listener.Configured.returnedZero p ⟨tick+4,3⟩ m u &&
          !Listener.Configured.returnedZero p ⟨tick+3,3⟩ m u do bad "exit"
    if site == 72 then
      let some _ := Listener.Positive.park p ⟨tick+1,3⟩ u | bad "wait"
      unless (Listener.Configured.shutdown p ⟨tick+1,3⟩ u).isNone do bad "invented wake"
    if site == 32 then
      unless Listener.header u do bad "loop"
      let .next v := m.dispatch u | bad "repeated accept"
      unless Mutex.Accept.sharedCopy v do bad "next copy"
  unless offers == 11 && denied == 7 do bad "coverage"
  IO.println "Echo checked 11 launches, 7 refusals, 2 shutdowns, 1 pending park, 2 loop headers and 5 absent tasks."
