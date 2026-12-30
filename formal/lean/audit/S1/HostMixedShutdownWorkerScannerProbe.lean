import HostMixedShutdownWorkerDecisionCertified
import HostMixedShutdownWorkerFork
import HostMixedShutdownPublicationBudget
import HostTaskRoundWorkerCut

/-! Compare the actual nested parser and its caller on both sides of
    the original 64-tick boundary, including an incomplete line. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Alone
open Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Mutex.Accept.Continuous
open Shutdown.Joint
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo worker " ++ msg))

private def replies (capped : Bool) (status : Int) (newline : Nat) : Machine.Tape emptyObs := fun i site =>
  if site.call.op == (Duration.SharedEntry.request 7).call.op then
    let bytes := List.replicate (newline-1) 70 ++ [10] ++ List.replicate (4096-newline) 90
    let r : Host.Reply := ⟨if i < 5 then status else 0,bytes⟩
    if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs site.call site.initial
  else if i < 2 then
    let xs := (if i == 0 || !capped then "" else "1").toUTF8.data.toList
    let r : Host.Reply := ⟨xs.length,xs.map UInt8.toFin ++ List.replicate (8-xs.length) 0⟩
    if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs site.call site.initial
  else if site.call.op == .accept then
    let r : Host.Reply := ⟨7,[]⟩
    if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs site.call site.initial
  else if site.call.op == .send then
    let r : Host.Reply := ⟨1,[]⟩
    if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs site.call site.initial
  else Rounds.oneByte i site

private def trial (p : Schema.Program) (capped : Bool) (status : Int) (newline : Nat) : IO Unit := do
  let input := {root with budget := ⟨400,3⟩,fuel := 512,next := 23}
  let req := HostReserve.VC.actual input grant (replies capped status newline)
  let .handoff v := Entry.Dispatch.start p req | bad "entry"
  let b : Budget := ⟨450,4⟩
  let m := Publication.model p req req 3 0 19 b
  let d := Interrupt.driver p 3 0 19 b m
  let .one (.running t) := start d v (if capped then 8 else 7) | bad "fork"
  let some (.live 10 parent) := t.tasks.read 1 | bad "listener"
  unless Again.atPC parent == 50 do bad s!"listener PC {Again.atPC parent}"
  let .spawn 14 c _ := m.dispatch parent | bad "spawn"
  let .next w := m.dispatch c | bad "activation"
  unless (Duration.SharedEntry.reply w 7).status == status do bad "admitted reply"
  let waiter : Int := if capped then 1 else 0
  let some (false,q) := Duration.SharedEntry.receive p b c | bad "opened"
  let some worker := p.fns[7]? | bad "worker"
  let some (atCall,borrowed) := Mutex.Accept.Continuous.run p worker b 7 q.ctrl q.data.host |
    bad "parser call"
  unless atCall.ticks == 27 && atCall.live.fid == 20 && atCall.saved.length == 2 &&
      borrowed.calls.live.fid == 20 && borrowed.calls.live.views == [0] &&
      borrowed.calls.room == 1 && borrowed.calls.saved.length == 2 do bad "stack"
  let bytes := Duration.SharedEntry.prefixBytes w 7
  unless bytes.length == status.toNat &&
      borrowed.calls.live.store.locals[0]? == some (EchoParse.input bytes) do bad "slice"
  let short := {b with steps := 27}
  unless spent Raw.machine short atCall &&
      (Mutex.Accept.Continuous.run p worker short 1 atCall borrowed).isNone do bad "short clock"
  let mut current := atCall
  let mut mem := borrowed
  let mut steps := 0
  for _ in [:200] do
    if current.live.fid != 20 then break
    let some (d,u) := Mutex.Accept.Continuous.run p worker b 1 current mem | bad "nested step"
    current := d
    mem := u
    steps := steps + 1
  let parsed := if newline ≤ status.toNat then newline else 0
  unless EchoFrameInput.expected bytes 4096 == parsed && current.live.fid == 7 &&
      current.saved.length == 1 && mem.calls.live.fid == 7 && mem.calls.saved.length == 1 &&
      mem.calls.room == 2 && mem.calls.live.store.locals[22]? == some (number parsed .Usize) &&
      mem.world.history.length == borrowed.world.history.length do bad "parser return"
  if status == 4 && current.ticks ≤ 64 then bad "extended clock"
  let some (atEnd,state) := Mutex.Accept.Continuous.run p worker b
    (Duration.SharedEntry.Walk.Scan.Decision.positions parsed) current mem | bad "dispatch"
  unless atEnd.ticks == current.ticks + Duration.SharedEntry.Walk.Scan.Decision.elapsed parsed &&
      place Raw.machine atEnd.live.stack == (if parsed == 0 then 47 else 35) &&
      state.calls.live.store.locals[23]? == some (number parsed .Usize) &&
      state.calls.live.store.locals[18]? == some (bit false) do bad "dispatch state"
  if parsed != 0 && state.calls.live.store.locals[26]? != some EchoSend.fresh then bad "progress"
  if parsed != 0 then
    let some (sendCtrl,sendMem) := Mutex.Accept.Continuous.run p worker b 1 atEnd state | bad "send call"
    unless sendCtrl.ticks == atEnd.ticks+1 && sendCtrl.live.fid == 5 &&
        sendCtrl.saved.length == 2 && sendMem.calls.room == 1 do bad "sender stack"
    let mut ctrl := sendCtrl
    let mut working := sendMem
    for _ in [:250] do
      if ctrl.live.fid != 5 then break
      let some (d,u) := Mutex.Accept.Continuous.run p worker b 1 ctrl working | bad "send step"
      ctrl := d
      working := u
    unless ctrl.live.fid == 7 && ctrl.saved.length == 1 && working.calls.room == 2 &&
        working.calls.live.store.locals[27]? == some (number parsed .Usize) &&
        working.world.history.length == state.world.history.length + parsed &&
        ctrl.ticks > sendCtrl.ticks do bad "returned count"
    let sent := Mutex.Accept.WorkerTurn.install w ctrl working
    unless Workers.evaluate p b waiter sent do bad "writeback"
    if Workers.evaluate p {b with steps := sendCtrl.ticks} waiter sent then bad "short writeback"
  let resumedShort := {b with steps := atEnd.ticks-1}
  if (Mutex.Accept.Continuous.run p worker resumedShort
      (Duration.SharedEntry.Walk.Scan.Decision.positions parsed) current mem).isSome then
    bad "dispatch time"
  -- Inject the overflow result at the return boundary with the actual continuation.
  let oversized := EchoReceive.put mem.calls.live.store 22 (number EchoBuffer.overflow .Usize)
  let changed := {mem with calls := HostLive.Machine.put mem.calls oversized}
  let some (stopped,st) := Mutex.Accept.Continuous.run p worker b 8 current changed | bad "sentinel"
  unless stopped.ticks == current.ticks+7 && place Raw.machine stopped.live.stack == 47 &&
      st.calls.live.store.locals[18]? == some (bit true) &&
      st.calls.live.store.locals[23]? == some (number EchoBuffer.overflow .Usize) &&
      st.calls.live.store.locals[26]? == mem.calls.live.store.locals[26]? do bad "overflow state"
  let locked := Mutex.Accept.WorkerTurn.install w stopped st
  let exact := {b with steps := stopped.ticks+36+(decide (waiter ≠ 0)).toNat}
  unless Workers.evaluate p exact waiter locked do bad "overflow close"
  if Workers.evaluate p {exact with steps := stopped.ticks+26} waiter locked ||
      Workers.evaluate p exact (1-waiter) locked then bad "overflow controls"
  let back := Mutex.Accept.WorkerTurn.install w current mem
  let some (.lock first) := Mutex.Accept.Continuous.locate p b q | bad "before"
  let some (.lock last) := Mutex.Accept.Continuous.locate p b back | bad "after"
  unless first == 7 + steps + last && Workers.evaluate p b waiter back do bad "retirement"
  if Workers.evaluate p b (1-waiter) back then bad "wrong waiter"

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := Duration.SharedEntry.inspect bs | bad "decode"
  unless Duration.SharedEntry.statusTypes p && Duration.layout p && Duration.clearEntry p do
    bad "source"
  unless EchoFrameInput.verified bs && Mutex.Accept.Parser.check p &&
      Duration.SharedEntry.Walk.Scan.types p && Duration.SharedEntry.Walk.Scan.resultType p do
    bad "parser checks"
  unless EchoSend.verify bs && Duration.SharedEntry.Walk.Send.check p &&
      EchoBudget.Guards.SendLoop.valid p && EchoBudget.Guards.FrameLoop.valid p &&
      Duration.SharedEntry.Walk.Exit.checked p && EchoBudget.checked p do bad "worker credit"
  let some g := p.fns[7]? | bad "function"
  unless Duration.SharedEntry.Walk.Scan.Decision.locals p &&
      Duration.SharedEntry.Walk.Scan.Decision.acceptsRecord p do bad "return checks"
  for i in [19,20,21,22,23,24,25,26] do
    let some temporary := g.locals[i]? | bad "local"
    let changed := {g with locals := g.locals.set i {temporary with ty := .Int .U16}}
    let q := {p with fns := p.fns.set 7 changed}
    if Duration.SharedEntry.Walk.Scan.types q && Duration.SharedEntry.Walk.Scan.resultType q &&
        Duration.SharedEntry.Walk.Scan.Decision.locals q &&
        Duration.SharedEntry.Walk.Scan.Decision.acceptsRecord q then
      bad "mutated declaration"
  for capped in [false,true] do
    for (n,lf) in ([(1,2),(3,2),(4,4)] : List (Int × Nat)) do
      trial p capped n lf
  IO.println "Echo checked 6 nested parser returns, 6 shifted locks, 6 overflow closes, 4 send returns and 42 refusals."
