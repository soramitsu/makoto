import HostMixedShutdownPublicationScan
import HostTaskRoundWorkerCut

/-! Exercise both sides of both allocator cutoffs with opposite
    caller and service answers. Neither refusal requires a tape
    horizon. A successful launch must pass a separate drain check. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Alone
open Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Mutex.Accept.Continuous
open Shutdown.Joint
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo publication " ++ msg))

private def replies (deep : Bool) : Machine.Tape emptyObs := fun i site =>
  if i < 2 then
    let xs := (if i == 0 || !deep then "" else "1").toUTF8.data.toList
    let r : Host.Reply := ⟨xs.length,xs.map UInt8.toFin ++ List.replicate (8-xs.length) 0⟩
    if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs site.call site.initial
  else if site.call.op == .accept then
    let r : Host.Reply := ⟨7,[]⟩
    if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs site.call site.initial
  else Rounds.oneByte i site

private def worker : Budget := ⟨107,4⟩

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  unless Publication.checked p worker 20 do bad "source"
  if Publication.checked p worker 13 || Publication.checked p ⟨0,4⟩ 20 then bad "budget"
  let mut denied := 0
  let mut dropped := 0
  let mut grants := 0
  for depth in [2,3] do
    let tape := replies (depth == 3)
    let input := {root with budget := ⟨400,depth⟩,fuel := 512,next := 23}
    let .handoff v := Entry.Dispatch.start p (HostReserve.VC.actual input grant tape) | bad s!"entry {depth}"
    for extra in [1,2,6,7] do
      for x in [false,true] do
        for y in [false,true] do
          let o := fun i => if i == 23 then x else if i == 24 then y else true
          let a := {input with budget := ⟨v.ctrl.ticks+extra,depth⟩}
          let req := HostReserve.VC.actual a o tape
          let service := {req with budget := ⟨1,depth⟩,next := 41,oracle := fun i => !(o i)}
          let .handoff u := Entry.Dispatch.start p req | bad "caller"
          let some setup := Publication.readSetup p req u | bad "setup"
          unless setup.fd >= 0 && (depth == 2 || setup.cap == 1) do bad s!"slots {setup.fd} {setup.cap}"
          let first := if extra > 1 then x else !x
          let second := if extra > 6 then y else !y
          let m := Publication.model p req service depth 57 20 worker
          let scan := Publication.scan p req service 57 20 worker
          if first && second then
            let .one (.running t) := start m u 6 | bad "launch"
            let some (.live 10 w) := t.tasks.read 1 | bad "parent"
            unless Again.atPC w == 25 && t.tasks.next == 2 && t.cells.next == 3 &&
                Publication.granted req service u && !(scan 0 u) do bad "publication"
            grants := grants+1
          else
            let turns := if first then 6 else 3
            let .one (.exit value) := start m u turns | bad "refusal"
            unless value == number 2 .U8 && !(Publication.granted req service u) &&
                Publication.limit req service worker 0 u == turns && scan 0 u do bad "status"
            if Shutdown.Joint.complete p depth 57 20 worker m turns (Signal.fresh u) then
              bad "ordinary status counted as zero"
            if first then dropped := dropped+1 else denied := denied+1
  unless (denied,dropped,grants) == (16,8,8) do bad "totals"
  IO.println "Echo publication at depths 2 and 3 covered 16 mutex refusals, 8 counter refusals and 8 launches."
  unless files.contains "--drain" do return
  let a := HostReserve.VC.actual {root with budget := ⟨75,3⟩,fuel := 92} grant (replies true)
  let .handoff q := Entry.Dispatch.start p a | bad "drain"
  unless Publication.scan p a a 57 20 worker 1 q do bad "complete"
  IO.println "Echo publication checked the granted drain at capacity one."
