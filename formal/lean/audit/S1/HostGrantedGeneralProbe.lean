import HostGrantedGeneralRelease

/-! Replay caller-only, split and renewal-only publication,
    with opposite answers at the unused allocation sites. Exercise
    both depth paths, displaced cursors and a finite service cap. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant inputsAt)
open Entry.Dispatch.Rules.Levels.Coverage
open Projected.Grant
open Transcript.Startup
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Passage.Frontier.ListenerSteps.Balance.Handles
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (why : String) : IO α := throw (IO.userError why)

private def capped : Machine.Tape emptyObs := fun i site =>
  if i < 2 then
    let xs := (if i == 0 then "" else "1").toUTF8.data.toList
    let r : Host.Reply := ⟨xs.length,xs.map UInt8.toFin ++ List.replicate (8-xs.length) 0⟩
    if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs site.call site.initial
  else inputsAt 7 i site

private def exercise (p : Schema.Program) (depth k extra : Nat) (one two : Bool) : IO Unit := do
  let input := {root with budget := ⟨400,depth⟩,next := k,fuel := 512}
  let tape := inputsAt 7
  let .handoff v := Entry.Dispatch.start p (HostReserve.VC.actual input grant tape) | bad "start"
  let a := {input with budget := ⟨v.ctrl.ticks+extra,depth⟩}
  let o := fun i => if i == k then (extra > 1 && one) else (i == k+1 && extra > 6 && two)
  let pick := fun (_ : HostReserve.VC.Input) i =>
    if i == 0 then (extra ≤ 1 && one) else (i == 1 && extra ≤ 6 && two)
  let req := HostReserve.VC.actual a o tape
  let .handoff w := Entry.Dispatch.start p req | bad "missing handoff"
  let plain := Metered.relativeRequest req
  let q := Metered.initialOf req w
  let service := Metered.renew pick req
  let oracle := Metered.answers plain service q
  unless oracle 0 == one && oracle 1 == two && !(oracle 2) do bad "wrong grant source"
  let m := Metered.current p pick 57 19 Raw.EchoBudget.worker req
  let accepted := Metered.inspect p pick 57 19 req w
  if one && two then
    let some t := accepted | bad s!"publication depth={depth} cursor={k} extra={extra}"
    let some (.running u) := execute m (Tasks.initial 10 w) (List.replicate 6 (1,false)) | bad "six turns"
    let some (.live 10 parent) := u.tasks.read 1 | bad "listener"
    unless t.tasks.next == 2 && u.cells.next == t.cells.next && t.cells.next == 3 &&
        parent.data.next == k+2 && policy.view.stack parent == [101,102] do bad "projected launch"
    let some (.running later) := execute m (.running u) [(1,false),(1,true)] | bad "fork"
    unless Family.workers later == [2] do bad "worker"
    let changed := {w with data := {w.data with next := k+1}}
    if (Metered.inspect p pick 57 19 req changed).isSome then bad "advanced cursor accepted"
  else
    if accepted.isSome then bad "refusal accepted"
    let turns := if one then 6 else 3
    let some (.exit statusOut) := execute m (Tasks.initial 10 w) (List.replicate turns (1,false)) | bad "missing refusal"
    unless statusOut == number 2 .U8 do bad "refusal status"

def main (args : List String) : IO Unit := do
  let [file] := args | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := Transcript.echo bs | bad "decode"
  unless Publication.checked p Raw.EchoBudget.worker 19 && Observation.accepts p do bad "source"
  for (depth,k) in [(2,0),(3,23),(7,41)] do
    for extra in [1,2,6,7] do
      exercise p depth k extra true true
      exercise p depth k extra false true
      exercise p depth k extra true false
  let req := HostReserve.VC.actual {root with budget := ⟨400,3⟩,fuel := 512} grant capped
  let .handoff w := Entry.Dispatch.read bs req | bad "finite handoff"
  let some setup := Publication.readSetup p req w | bad "finite setup"
  unless setup.cap == 1 do bad "finite cap"
  if (Metered.inspect p (fun _ => grant) 57 19 req w).isSome then bad "accepted finite cap"
  IO.println "Echo arbitrary listener verified 12 launches and forks, 24 refusals, 12 displaced-cursor mutations and one finite-cap exclusion across depths 2, 3 and 7."
