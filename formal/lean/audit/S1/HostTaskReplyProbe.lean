import HostTaskReplyReady
import HostMixedCapacityResumed

/-! Use the real controller after both grants and a variable number
    of retries. Edit only the two switches after spawn to check the
    need for the stronger input guard. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Alone
open Coverage.Transcript.Startup.Reader.Limit.Decision
open Listener.Configured
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo task reply " ++ msg))

private def tape (limit : String) (retry : Nat) : Machine.Tape emptyObs := fun n site =>
  let xs := (if n == 0 then "" else limit).toUTF8.data.toList
  let r : Host.Reply := if n < 2 then
    ⟨xs.length,xs.map UInt8.toFin ++ List.replicate (8-xs.length) (0 : Fin 256)⟩
    else if n == 2 then ⟨1,[]⟩
    else if n < retry+3 then ⟨-1,[]⟩ else ⟨42,[]⟩
  if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
  else Host.fallback emptyObs site.call site.initial

private def changes (p : Schema.Program) (b worker : Budget) (q : Mutex.Start) : IO Unit := do
  let .block w :: tail := q.ctrl.live.stack | bad "input window"
  let some s := w.body[10]? | bad "launch"
  for body in [w.body.set 15 s,w.body.set 16 s,w.body ++ [s]] do
    let stack := Raw.Cont.block {w with body} :: tail
    let c := {q.ctrl with live := {q.ctrl.live with stack}}
    let broken := {q with ctrl := c}
    unless (send p b worker broken).isSome && !Reply.source broken do bad "changed return"

private def check (p : Schema.Program) (m : Mutex.Machine) (worker : Budget)
    (depth : Nat) (q : Mutex.Start) : IO Unit := do
  let b := time depth 57 20 q
  let some (u,_) := send p b worker q | bad "launch"
  unless Reply.source q && u.ctrl.ticks == q.ctrl.ticks+5 do bad "shape"
  changes p b worker q
  for j in [none,some 2,some 89] do
    let a := Mutex.Accept.back u j
    let some (id,v) := Listener.Configured.resume p (time depth 0 4 a) a | bad "conversion"
    let .next w := m.dispatch a | bad "dispatch"
    unless place machine a.ctrl.live.stack == 55 && id == j &&
        (Listener.Configured.resume p (time depth 0 3 a) a).isNone do bad "clock"
    for endAt in [v,w] do
      unless endAt.ctrl.ticks == q.ctrl.ticks+9 && endAt.data.next == q.data.next &&
          endAt.data.host.calls.room == q.data.host.calls.room &&
          endAt.data.host.world.history == q.data.host.world.history &&
          (endAt.aux 35).isNone && (endAt.aux 36).isNone && (endAt.aux 37).isNone &&
          (endAt.aux 39).isNone do bad "returned data"
      if j.isSome then
        unless Listener.header endAt do bad "header"
      else
        unless place machine endAt.ctrl.live.stack == 61 do bad "close"
        let some (.record 3 []) := endAt.aux 38 | bad "record"
        let .atomic 2 3 _ := m.dispatch endAt | bad "charge"

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  unless Reply.checked p do bad "source"
  let worker : Budget := ⟨106,4⟩
  let mut count := 0
  for (depth,limit) in [(2,""),(3,""),(3,"2"),(8,"7171")] do
    for retry in [0,3] do
      let input := {root with budget := ⟨400,depth⟩,fuel := 512,next := 23}
      let req := HostReserve.VC.actual input grant (tape limit retry)
      let .handoff a := Entry.Dispatch.start p req | bad "reader"
      let d := FirstWrap.serving p req depth 57 20 worker .resuming
      let m := Constructor.machine p req.budget req.oracle d
      let turns := (if limit.isEmpty then 7 else 8)+retry
      let .one (.running t) := start m a turns | bad "offer"
      let some (.live 10 q) := t.tasks.read 1 | bad "parent"
      check p m worker depth q
      check p m worker depth {q with aux := setSlot q.aux 38 (some (.record 3 []))}
      count := count+2
  unless count == 16 do bad "counts"
  IO.println "Echo task replies 16 refusals, 32 detachments and 16 atomic requests. Rejected 48 short clocks and 48 edits beyond the launch."
