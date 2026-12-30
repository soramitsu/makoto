import HostTaskReplyComplete
import HostMixedCapacityResumed

/-! Replay two successive refusals from the real listener. Use both
    close statuses, the two U64 extremes and an interior word. The
    original close receipt must be replaced on the second refusal. -/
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
    else if n < retry+3 then ⟨-1,[]⟩ else if site.call.op == .netClose then
      ⟨if n == retry+4 then 0 else -1,[]⟩ else ⟨Int.ofNat (n-retry+39),[]⟩
  if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
  else Host.fallback emptyObs site.call site.initial

open Listener.Configured.Reply

private def check (p : Schema.Program) (m : Mutex.Machine) (worker : Budget)
    (depth : Nat) (q : Mutex.Start) (fd status : Int) : IO Mutex.Start := do
  let some (f,x) := Refusal.inspect p q | bad "checks"
  unless x == fd && Refusal.slots f && Reply.source q do bad "sites"
  let some _ := send p (time depth 57 20 q) worker q | bad "send"
  let .spawn 14 _ back := m.dispatch q | bad "spawn"
  let .next v := m.dispatch (back none) | bad "dispatch"
  let .atomic 2 3 (.fetchAddWrap amount applyWord) := m.dispatch v | bad "charge"
  unless amount == EchoCounter.word 1 && (denied p (time depth 0 2 v) v).isNone do
    bad "charge clock"
  let wrong := {q with aux := setSlot q.aux 17 (some (.shared (.atomic 4)))}
  let clash := {q with aux := setSlot q.aux 43 (some (.record 3 []))}
  unless (Refusal.inspect p wrong).isNone && (Refusal.inspect p clash).isNone do bad "slots"
  let mut last := q
  for y in ([0,71,18446744073709551615] : List Int) do
    let w := applyWord (EchoCounter.word y)
    unless (countedAt p (time depth 0 0 w) w).isNone &&
        (countedAt p (time depth 0 1 w) w).isSome && Cycle.pending w do bad "copy clock"
    let .next t := m.dispatch w | bad "copy"
    let s := (store t).locals
    unless Listener.header t && Cycle.vacantWord t && t.ctrl.ticks == q.ctrl.ticks+13 &&
        t.data.next == q.data.next && t.data.stock == q.data.stock &&
        t.data.host.world.history.length == q.data.host.world.history.length + 1 &&
        s[40]? == some (number status .I64) && s[41]? == s[40]? &&
        s[42]? == some (EchoCounter.word y) && s[43]? == s[42]? do bad "receipt"
    let some (.record 3 []) := t.aux 38 | bad "error frame"
    last := t
  let invalid := applyWord (EchoCounter.word 18446744073709551616)
  unless (countedAt p (time depth 57 20 invalid) invalid).isNone do bad "unsigned overflow"
  return last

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
      let t ← check p m worker depth q 42 0
      let .next u := m.dispatch t | bad "repeat"
      let _ ← check p m worker depth u 44 (-1)
      count := count+2
  unless count == 16 do bad "counts"
  IO.println "Echo refused launches 16, including 8 repeated. Checked 48 header returns. Rejected 64 short clocks, 32 slot edits and 16 oversized words."
