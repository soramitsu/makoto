import HostMixedShutdownGuardsCertificate
import HostMixedShutdownPassageBalanceRoutes
import HostTaskRoundWorkerCut

/-! Check a repeated receive, two frames, a short write and
    shifting a two-byte suffix. Inject stale or impossible samples
    and changed ordinary path lengths as negative controls. -/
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
  throw (IO.userError ("Echo worker guard " ++ msg))

private def stream : Machine.Tape emptyObs := fun i site =>
  let r : Host.Reply :=
    if site.call.op == (Duration.SharedEntry.request 7).call.op then
      if i == 4 then ⟨3,10::90::List.replicate 4094 10⟩
      else ⟨if i == 8 then 1 else 0,List.replicate 4096 10⟩
    else if site.call.op == .send then ⟨1,[]⟩
    else if i == 0 then ⟨0,List.replicate 8 0⟩
    else if i == 1 then ⟨1,49::List.replicate 7 0⟩
    else if site.call.op == .accept then ⟨7,[]⟩
    else (Rounds.oneByte i site).val
  if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
  else Host.fallback emptyObs site.call site.initial

open EchoBudget.Guards (route walk before capture inferRoute finishes)
open EchoBudget (worker)

private def trial (p : Schema.Program) : IO Unit := do
  let b := worker
  let some f := p.fns[7]? | bad "service body"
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
  let some (.live 14 w) := u.tasks.read 2 | bad "worker"
  let some (.live 14 child) := r.tasks.read 2 | bad "spawned worker"
  let some (false,scan) := Duration.SharedEntry.receive p b child | bad "scanner entry"
  let mut watch := EchoBudget.Guards.active
  let mut v := w
  let mut sizes := ([] : List Nat)
  for i in [:2] do
    let some (.lock n) := locate p b v | bad s!"missing lock {i}"
    let some out := walk p f b n watch v.ctrl v.data.host | bad s!"guard {i}"
    unless before p b v.ctrl out.choices do bad "early boundary"
    let some d := capture p v out | bad "capture"
    unless out.samples.here == [.seen (.receive i)] do bad "outer sample"
    watch := out.samples
    v := back d 23
    sizes := sizes ++ [n]
  let some (.add k) := locate p b v | bad "increment"
  IO.println s!"Guarded segments {sizes} then {k}."
  let some e := route p f b k sizes EchoBudget.Guards.active w | bad "full guarded route"
  unless Terminal.check p b 1 e && Workers.evaluate p b 1 w do bad "terminal"
  let some inferred := inferRoute p f b (Early.allowance b w) EchoBudget.Guards.active w
    | bad "inference from activation"
  unless inferred.after.ticks == e.after.ticks && Terminal.check p b 1 inferred do bad "charge"
  unless finishes p f b EchoBudget.Guards.first 1 scan do bad "inference from scanner"
  if finishes p f b EchoBudget.Guards.first 0 scan ||
      (inferRoute p f b 1 EchoBudget.Guards.first scan).isSome then bad "automatic controls"
  if (route p f b k (0::sizes) EchoBudget.Guards.active w).isSome then bad "premature boundary"
  if (route p f b (k+1) [] watch v).isSome then bad "missed increment"
  if (route p f b k [] EchoBudget.Guards.active v).isSome then bad "forgotten outer loop"
  let stale : EchoBudget.Guards.Watch := ⟨[.seen (.receive 0)],[[]]⟩
  if (route p f b k [] stale v).isSome || finishes p f b stale 1 v then bad "stale round number"
  IO.println "Inferred the route from both entry points. Waiter, depth and stale sample refused."

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := Duration.SharedEntry.inspect bs | bad "decode"
  unless EchoBudget.checked p do bad "budget"
  trial p
  IO.println "All five loop guards checked with short writes, repeated receives and early exit."
