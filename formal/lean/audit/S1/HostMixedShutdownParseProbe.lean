import HostMixedShutdownParseComplete
import HostMixedShutdownWorkerFork
import HostMixedShutdownPublicationBudget
import HostTaskRoundWorkerCut

/-! Parse two complete lines and the incomplete suffix during
    a single receive. Check the fresh extent, the bytes lent on
    every call and the exact tick at which a short clock stalls. -/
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

private def replies (capped : Bool) : Machine.Tape emptyObs := fun i site =>
  if site.call.op == (Duration.SharedEntry.request 7).call.op then
    let bytes := [65,10,66,67,10,68,69] ++ List.replicate (4096-7) 90
    let r : Host.Reply := ⟨if i < 5 then 7 else 0,bytes⟩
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

private def parsed (p : Schema.Program) (worker : Schema.Func) (b : Budget)
    (c : Raw.Config Window) (m : Mutex.Accept.WorkerTurn.Mem) :
    IO (Raw.Config Window × Mutex.Accept.WorkerTurn.Mem × Nat) := do
  let mut current := c
  let mut mem := m
  let mut steps := 2
  for _ in [:200] do
    if current.live.fid != 20 then break
    let some (d,u) := Mutex.Accept.Continuous.run p worker b 1 current mem | bad "nested step"
    current := d
    mem := u
    steps := steps + 1
  return (current,mem,steps)

private def trial (p : Schema.Program) (capped : Bool) : IO Unit := do
  let input := {root with budget := ⟨400,3⟩,fuel := 512,next := 23}
  let req := HostReserve.VC.actual input grant (replies capped)
  let .handoff v := Entry.Dispatch.start p req | bad "entry"
  let b : Budget := ⟨1600,4⟩
  let m := Publication.model p req req 3 0 19 b
  let d := Interrupt.driver p 3 0 19 b m
  let .one (.running t) := start d v (if capped then 8 else 7) | bad "fork"
  let some (.live 10 parent) := t.tasks.read 1 | bad "listener"
  unless Again.atPC parent == 50 do bad s!"listener PC {Again.atPC parent}"
  let .spawn 14 c _ := m.dispatch parent | bad "spawn"
  let .next w := m.dispatch c | bad "activation"
  unless (Duration.SharedEntry.reply w 7).status == 7 do bad "admitted reply"
  let some (false,q) := Duration.SharedEntry.receive p b c | bad "opened"
  let some worker := p.fns[7]? | bad "worker"
  let cases : List (List Int × Nat) := [([65,10,66,67,10,68,69],2),([66,67,10,68,69],3),([68,69],0)]
  let mut current := q.ctrl
  let mut mem := q.data.host
  for (bytes,answer) in cases do
    for _ in [:480] do
      if current.live.fid == 7 && place Raw.machine current.live.stack == 24 then break
      let some (d,u) := Mutex.Accept.Continuous.run p worker b 1 current mem |
        bad "before range check"
      current := d
      mem := u
    unless current.live.fid == 7 && place Raw.machine current.live.stack == 24 &&
        mem.calls.live.store.locals[5]? == some (number bytes.length .Usize) do bad "extent"
    let some (atCall,borrowed) := Mutex.Accept.Continuous.run p worker b 2 current mem |
      bad "parser call"
    unless atCall.ticks == current.ticks+2 && atCall.live.fid == 20 &&
        atCall.saved.length == 2 && borrowed.calls.live.fid == 20 &&
        borrowed.calls.live.views == [0] && borrowed.calls.room == 1 &&
        borrowed.calls.live.store.locals[0]? == some (EchoParse.input bytes) do bad "slice"
    let short := {b with steps := atCall.ticks}
    if (Mutex.Accept.Continuous.run p worker short 1 atCall borrowed).isSome then bad "parser limit"
    let start := current
    let initial := mem
    let (resume,after,steps) ← parsed p worker b atCall borrowed
    current := resume
    mem := after
    unless current.live.fid == 7 && place Raw.machine current.live.stack == 26 &&
        current.saved.length == 1 && mem.calls.live.fid == 7 && mem.calls.saved.length == 1 &&
        mem.calls.room == 2 && mem.calls.live.store.locals[22]? == some (number answer .Usize) &&
        mem.world.history.length == initial.world.history.length do bad "parser result"
    let extra := 109
    let late := {start with ticks := start.ticks+extra}
    let some (d,u) := Mutex.Accept.Continuous.run p worker b steps late initial | bad "late entry"
    unless d.ticks == current.ticks+extra && d.live.fid == 7 &&
        place Raw.machine d.live.stack == 26 && u.calls.live.store.locals == mem.calls.live.store.locals do
      bad "changed result"
    if (Mutex.Accept.Continuous.run p worker {b with steps := d.ticks-1} steps late initial).isSome then
      bad "late cutoff"
    IO.println s!"mode {capped} size {bytes.length} tick {start.ticks} to {current.ticks} over {steps}"

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := Duration.SharedEntry.inspect bs | bad "decode"
  unless EchoFrameInput.verified bs && Mutex.Accept.Parser.check p &&
      Duration.SharedEntry.Walk.Scan.types p && Duration.SharedEntry.Walk.Scan.resultType p &&
      EchoBudget.Guards.FrameLoop.valid p do bad "parser checks"
  for capped in [false,true] do trial p capped
