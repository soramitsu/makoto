import HostTaskPositiveTrace
import HostMixedSoloRun

/-! Decode the released Echo program. Parse real environment replies
    before entering the scheduler as job one. A separate store mutation
    exercises the full u64 bound beyond the parser's decimal buffer. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Ceiling
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo task_current " ++ msg))

private def settings (port limit : String) : Machine.Tape emptyObs := fun n site =>
  let xs := (if n == 0 then port else limit).toUTF8.data.toList
  let r : Host.Reply := if n < 2 then
    ⟨xs.length,xs.map UInt8.toFin ++ List.replicate (8-xs.length) (0 : Fin 256)⟩
    else ⟨1,[]⟩
  if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
  else Host.fallback emptyObs site.call site.initial

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  let some g := p.fns[35]? | bad "task_current declaration"
  let some f := p.fns[10]? | bad "main declaration"
  let cases : List (String × String × Int) :=
    [("","1",1),("7171","2",2),("65535","65535",65535),("12q","01234",1234),
      ("","0",0),("65536","-1",0)]
  for (port,limit,x) in cases do
    let rs := settings port limit
    let z := reference root rs 400
    let .handoff q0 := Entry.Dispatch.start p z | bad "handoff"
    let a := {z with oracle := grant}
    let rest := Clock.renew p a 57 20 ⟨106,4⟩
    let tail := Listener.listener p 3 57 20 rest
    let m := Constructor.machine p a.budget grant tail
    let .one (.running t) := Coverage.Transcript.Startup.Offset.Alone.start m q0 6 | bad "startup"
    let some (.live _ q) := t.tasks.read 1 | bad "main job"
    unless place machine q.ctrl.live.stack == 25 &&
        (store q).locals[3]? == some (number x .U64) do bad s!"site 25 for {port}/{limit}"
    if x == 0 then
      unless (Listener.Positive.setup p 3 q).isNone do bad "zero must take site 27"
      continue
    let some u := Listener.Positive.setup p 3 q | bad s!"setup {port}/{limit}"
    unless u.ctrl.ticks == q.ctrl.ticks + 7 && Listener.Positive.header u &&
        (store u).locals[3]? == some (number x .U64) &&
        (store u).locals[20]? == some (number 1 .U64) &&
        (store u).locals[21]? == some (number 1 .U64) &&
        (store u).locals[22]? == some (number 0 .U64) &&
        u.data.host.world.history == q.data.host.world.history &&
        u.data.next == q.data.next && u.data.stock == q.data.stock do bad "main identity"
    if x == 1 then
      let b := Listener.Positive.clock 3 q
      let some v := Listener.Positive.steps b p f [25,26] q | bad "prefix"
      let tight := {b with steps := v.ctrl.ticks}
      unless (Listener.Positive.identify p tight v).isNone do bad "exhausted clock"
      unless (Listener.Positive.identify p b q).isNone do bad "wrong call site"
      for broken in [{g with intrinsic := none},{g with body := some []},
          {g with ret := .Int .I64},{g with effects := []}] do
        let changed := {p with fns := p.fns.set 35 broken}
        unless (Listener.Positive.setup changed 3 q).isNone do bad "wrong declaration"
      let later := {q.ctrl with ticks := 999999}
      let withLimit := fun y => Mutex.movedTo q later (Raw.Full.Goal.EchoReceive.put (store q) 3 (number y .U64))
      let some hi := Listener.Positive.setup p 3 (withLimit (2^64-1)) | bad "u64 upper bound"
      unless hi.ctrl.ticks == 1000006 &&
          (Listener.Positive.setup p 3 (withLimit (2^64))).isNone do bad "u64 overflow"
  IO.println "Echo task_current: 4 positive setups, 2 zero paths, main job 1, 7 ticks, u64 bounds, 6 rejections"
