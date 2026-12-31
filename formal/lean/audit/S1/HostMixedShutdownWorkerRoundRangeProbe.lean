import HostMixedShutdownWorkerRoundMaximal
import HostMixedShutdownPassageBalanceRoutes
import HostTaskRoundWorkerCut

/-! Run the actual listener through the first three locks with
    the quoted allowance and a larger worker and listener budget.
    Reject insufficient allowances and a dropped closure. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Alone
open Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Mutex.Accept.Continuous
open Shutdown.Joint
open Coverage.Transcript.Startup
open Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter
open Passage.Frontier.ListenerSteps.Balance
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

private def trial (p : Schema.Program) (b : Budget) (slice : Nat) : IO Unit := do
  unless EchoBudget.fundedWorker p b && Publication.checked p b slice do bad "reserve"
  let input := {root with budget := ⟨400,3⟩,fuel := 512,next := 0}
  let req := HostReserve.VC.actual input grant (Observation.tape emptyObs stream)
  let .handoff v := Entry.Dispatch.start p req | bad "entry"
  let m := Publication.model p req (Both.fromPolicy (fun _ => grant) input) 3 0 slice b
  let d := Interrupt.driver p 3 0 slice b m
  let .one (.running t) := start d v 8 | bad "startup"
  let some r := Tasks.Selection.select d t 1 {grant := true} | bad "spawn"
  let some u := Tasks.Selection.select d r 2 {grant := false} | bad "activate"
  let fork : Schedule.Pick := (1,.normal {grant := true})
  let launch : Schedule.Pick := (2,.normal {grant := false})
  let some (.running after) := Tasks.Selection.Terminal.play d (.running t) [fork,launch]
    | bad "replay"
  let some (.live 14 _) := u.tasks.read 2 | bad "activation"
  if (Tasks.Selection.Terminal.play d (.running t) [launch,fork]).isSome ||
      (Tasks.Selection.Terminal.play d (.running r) [(100,.normal {})]).isSome ||
      (Tasks.Selection.Terminal.play d (.exit (number 0 .Usize)) [fork]).isSome then
    bad "incorrect order, missing task or post-exit decision"
  let some (.live 14 w) := after.tasks.read 2 | bad "worker"
  unless Workers.evaluate p b 1 w && Workers.accepts p b 3 1 w do bad "connection"
  if Workers.accepts p b 2 1 w || Workers.evaluate p b 0 w then bad "changed route"

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := Duration.SharedEntry.inspect bs | bad "decoded worker"
  let some cost := EchoBudget.quoteWorker p | bad "quote"
  unless cost == 688366386365714 do bad "changed quote"
  trial p ⟨cost,4⟩ 19
  trial p ⟨cost+1,6⟩ 32
  if EchoBudget.fundedWorker p ⟨cost-1,4⟩ || EchoBudget.fundedWorker p ⟨cost,3⟩ ||
      EchoBudget.fundedWorker {p with fns := p.fns.take 14} ⟨cost,4⟩ ||
      supports bs p 18 then bad "insufficient"
  IO.println s!"Echo accepted workers at {cost} and {cost+1} ticks, with two exact selector replays and 14 refusal checks."
