import HostMixedShutdownWorkerEvaluate
import HostMixedShutdownBudgetEntry
import HostMixedShutdownPassageBalanceRoutes
import HostTaskRoundWorkerCut

/-! Provoke both source cutoffs and exercise a complete connection
    on the same admitted tape under the checked reserve. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Alone
open Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Mutex.Accept.Continuous
open Shutdown.Joint
open Coverage.Transcript.Startup
open Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo worker budget " ++ msg))

private def stream : Machine.Tape emptyObs := fun i site =>
  let r : Host.Reply :=
    if site.call.op == (Duration.SharedEntry.request 7).call.op then
      ⟨if i < 10 then 1 else 0,List.replicate 4096 10⟩
    else if site.call.op == .send then ⟨1,[]⟩
    else if i == 0 then ⟨0,List.replicate 8 0⟩
    else if i == 1 then ⟨1,49::List.replicate 7 0⟩
    else if site.call.op == .accept then ⟨7,[]⟩
    else (Rounds.oneByte i site).val
  if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
  else Host.fallback emptyObs site.call site.initial

private inductive Expected where
  | cutoff (writes site : Nat)
  | shallow
  | complete
  deriving BEq

private def trial (p : Schema.Program) (b : Budget) (expected : Expected) : IO Unit := do
  let input := {root with budget := ⟨400,3⟩,fuel := 512,next := 0}
  let req := HostReserve.VC.actual input grant (Observation.tape emptyObs stream)
  let .handoff v := Entry.Dispatch.start p req | bad "entry"
  let m := Publication.model p req (Both.fromPolicy (fun _ => grant) input) 3 0 19 b
  let d := Interrupt.driver p 3 0 19 b m
  let .one (.running t) := start d v 8 | bad "startup"
  let some (.live 10 parent) := t.tasks.read 1 | bad "listener"
  unless Again.atPC parent == 50 do bad s!"listener PC {Again.atPC parent}"
  let some r := Tasks.Selection.select d t 1 {grant := true} | bad "spawn"
  let some u := Tasks.Selection.select d r 2 {grant := false} | bad "activate"
  unless Publication.checked p b 19 do bad "source"
  let mut s := u
  for k in [:5] do
    let some (.live 14 w) := s.tasks.read 2 | bad "worker"
    let status := (Duration.SharedEntry.reply w 7).status
    unless w.ctrl.live.fid == 7 && status == (if k < 3 then 1 else 0) do bad s!"read at {k}"
    if k == 0 then
      let enough := Workers.evaluate p b 1 w
      unless enough == (expected == .complete) do bad "computed allowance"
      if enough then
        unless Workers.accepts p b 3 1 w do bad "three locks"
        if Workers.accepts p b 2 1 w || Workers.evaluate p b 0 w then bad "insufficient route"
        IO.println "The computed depth agrees with three locks. Two locks and a changed waiter failed."
    match d.dispatch w with
    | .fault .invalid => do
      if expected == .shallow then
        let some (.lock n) := locate p b w | bad "missing lock candidate"
        if (inspect p b n w).isSome then bad "insufficient depth accepted"
        unless k == 0 && w.ctrl.saved.length + 3 > b.depth do bad "different depth failure"
        IO.println "Depth three could not enter the first lock."
        return
      let .cutoff writes pc := expected | bad "unexpected cutoff"
      let some f := p.fns[7]? | bad "func"
      let .rejected .limit loc ticks := Raw.Full.drive Raw.machine eng p f b 900 w.ctrl w.data.host |
        bad "raw nonlimit"
      unless loc == pc && k == writes && ticks == b.steps+1 do bad "changed rejection"
      IO.println s!"Worker rejected at site {loc}, tick {ticks}, after {k} writes."
      return
    | .withLock _ _ _ =>
      let some (.lock n) := locate p b w | bad "missing lock"
      let some q := applyAt p b n s 2 | bad "record write"
      s := q
    | .atomic 2 3 _ =>
      unless expected == .complete && k == 3 do bad "early counter"
      let some final := Tasks.Selection.select d s 2 {grant := false} | bad "counter"
      let some (.live 14 after) := final.tasks.read 2 | bad "continuation"
      let .ret _ := d.dispatch after | bad "retire"
      let some done := Tasks.Selection.select d final 2 {grant := false} | bad "close"
      let some (.done 14 _) := done.tasks.read 2 | bad "worker still live"
      unless Tasks.Selection.readCell done 1 .mutex 2 == some (EchoLock.stats 3 3) &&
          Tasks.Selection.readCell done 2 .atomic 3 == some (EchoCounter.word 1) do
        bad "wrong final cells"
      IO.println "Worker completed three writes, incremented and retired."
      return
    | _ => bad "unexpected action"
  bad "missing exit"

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := Duration.SharedEntry.inspect bs | bad "decode"
  let some cost := EchoBudget.quoteWorker p | bad "unsupported syntax"
  unless cost == 688366386365714 && EchoBudget.checked p do bad s!"cost {cost}"
  let some closure := p.fns[14]? | bad "closure"
  let some code := closure.body | bad "body"
  if (EchoBudget.scan p 256 14 2 code).isSome || (EchoBudget.scan p 1 14 3 code).isSome ||
      (EchoBudget.limit 7 23).isSome then bad "unsupported scan accepted"
  IO.println s!"Decoded worker cost {cost} ticks at depth {EchoBudget.worker.depth}."
  trial p ⟨28,5⟩ (.cutoff 0 1)
  trial p ⟨250,5⟩ (.cutoff 2 9)
  trial p ⟨600,3⟩ .shallow
  trial p EchoBudget.worker .complete
