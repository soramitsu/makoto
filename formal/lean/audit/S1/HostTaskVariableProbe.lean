import HostTaskVariableInstall
import HostMixedSoloAll

/-! Replay actual configuration parsing through the first spawn.
    Test both entry cutoffs and compare the earlier fixed clock driver. -/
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
  let r : Host.Reply := if n < 2 then ⟨xs.length,xs.map UInt8.toFin ++ List.replicate (8-xs.length) (0 : Fin 256)⟩ else ⟨fd,[]⟩
  if ok : Host.Admitted obs site.call site.initial r then ⟨r,ok⟩
  else Host.fallback obs site.call site.initial

open Coverage.Transcript.Startup.Offset.Alone in
private def controls (m : Driver obs) (q : Node obs) : IO Unit := do
  let attempt := fun (act : Action obs) => start {m with dispatch := fun _ => act} q 1
  let k := fun _ : Raw.Full.Value => q
  let .blocked := attempt (.join 1 14 k) | bad "self join"
  let .blocked := attempt (.atomic 2 3 (.load k)) | bad "missing cell"
  let .blocked := attempt (.intoInner 2 .atomic 3 k) | bad "missing inner"
  let .one (.running _) := attempt (.host (fun _ => True) k) | bad "host"
  let .one (.fault .invalid) := attempt (.fault .invalid) | bad "fault"
  let .one (.exit _) := attempt (.ret (number 0 .U8)) | bad "return"
  let .one (.running r) := attempt (.newCell ⟨.atomic,3,number 0 .U64⟩ (fun _ => q))
    | bad "newCell"
  let .blocked := move m r (.atomic 1 4 (.load k)) | bad "wrong tag"
  let .again s _ := move m r (.atomic 1 3 (.store (number 2 .U64) q)) | bad "store"
  unless Tasks.Selection.readCell s 1 .atomic 3 == some (number 2 .U64) do bad "contents"
  let .again t _ := move m s (.intoInner 1 .atomic 3 k) | bad "remove"
  let .blocked := move m t (.intoInner 1 .atomic 3 k) | bad "already removed"

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  let worker : Budget := ⟨106,4⟩
  let mut positives := 0
  let mut failed := 0
  for (port,limit,n,i,wait) in [("","",32,29,false),("no","",74,64,false),
      ("8","",92,75,false),("","2",92,75,true),("7171","2",221,172,true),
      ("65535","65535",336,257,true),("65536","-1",223,176,false),
      ("12q","01234",272,212,true),("555555","11111111",34,31,false)] do
    let rs := settings port limit 1
    let a := HostReserve.VC.actual (budgets root n i) grant rs
    let .handoff q := Entry.Dispatch.start p a | bad s!"handoff {port} {limit}"
    unless q.ctrl.ticks+1 == i do bad "entry clock"
    for (fuel,steps) in [(n-1,i),(n,i-1)] do
      let .ordinary (.rejected .limit ..) :=
        Entry.Dispatch.start p (HostReserve.VC.actual (budgets root fuel steps) grant rs)
          | bad "entry limit"
    let rest := Clock.renew p a 57 20 worker
    let old := Constructor.machine p a.budget grant (Listener.listener p 3 57 20 rest)
    let m := Constructor.machine p a.budget grant (Listener.Configured.install p 3 57 20 worker rest)
    if i == 29 then controls m q
    let .one (.running before) := Coverage.Transcript.Startup.Offset.Alone.start m q 6
      | bad "setup"
    let some (.live _ v) := before.tasks.read 1 | bad "entry slot"
    unless v.ctrl.ticks == q.ctrl.ticks+10 && place machine v.ctrl.live.stack == 25 do bad "site"
    if i != 29 then
      let .fault _ := old.dispatch v | bad "expected earlier failure"
      failed := failed + 1
    let mut current := v
    if wait then
      let .next u := m.dispatch v | bad "task_current"
      unless u.ctrl.ticks == v.ctrl.ticks+7 &&
          (store u).locals[21]? == some (number 1 .U64) do bad "waiter"
      current := u
      positives := positives + 1
    let .next copy := m.dispatch current | bad "accept"
    unless copy.ctrl.ticks == v.ctrl.ticks + (if wait then 21 else 19) &&
        Mutex.Accept.sharedCopy copy do bad "copy"
    let .fork no yes := Coverage.Transcript.Startup.Offset.Alone.start m q 9 | bad "fork"
    for r in [no,yes] do
      let some (.live 10 parent) := r.tasks.read 1 | bad "parent"
      unless parent.ctrl.ticks == copy.ctrl.ticks+5 && parent.data.next == 2 do bad "post"
    let some (.live 14 child) := yes.tasks.read 2 | bad "worker"
    unless (no.tasks.read 2).isNone && child.ctrl.ticks == 0 &&
        (store child).locals[0]? == some (number 1 .I64) do bad "copies"
  unless (positives,failed) == (4,8) do bad "coverage"
  IO.println "Echo reached both spawn alternatives on 9 environment settings. Checked 9 handoffs, 18 entry limits, 4 positive waiters and 8 old driver failures."
