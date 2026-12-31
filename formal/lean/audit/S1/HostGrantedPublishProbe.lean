import HostGrantedPublishRelease

/-! The admission decision has no renewal minimum. Compare it with
    the six dispatched turns for three different minima and change
    each allocation authority independently. -/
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

private def exercise (p : Schema.Program) (depth k : Nat) : IO Unit := do
  let a := {root with budget := ⟨400,depth⟩,next := k,fuel := 512}
  let tape := inputsAt 7
  let .handoff first := Entry.Dispatch.start p (HostReserve.VC.actual a grant tape)
    | bad "initial dispatch"
  let extra := if depth == 2 then 2 else 6
  let input := {a with budget := ⟨first.ctrl.ticks+extra,depth⟩}
  for caller in [true,false] do
    let localGrant := fun j => j == k && caller
    let req := HostReserve.VC.actual input localGrant tape
    let .handoff v := Entry.Dispatch.start p req | bad "metered dispatch"
    for renewal in [true,false] do
      let pick := fun (_ : HostReserve.VC.Input) j => j == 1 && renewal
      let result := Metered.Automatic.grantReady p pick req v
      unless result == (caller && renewal) do bad "changed allocation authority"
      for minimum in [0,19,701] do
        let actual := Metered.inspect p pick minimum 19 req v
        unless actual.isSome == result do bad "changed trace decision"
        if let some t := actual then
          let some (.live 10 parent) := t.tasks.read 1 | bad "missing parent"
          unless t.tasks.next == 2 && t.cells.next == 3 &&
              parent.data.next == 2 && policy.view.stack parent == [101,102] do
            bad "wrong published cells or owners"
      if result then
        if Metered.Automatic.grantReady p pick {req with fid := 9} v then bad "entry mutation"
        if Metered.Automatic.grantReady p pick {req with args := [number 0 .U8]} v then
          bad "argument mutation"
        let short := {req with budget := {req.budget with depth := 1}}
        if Metered.Automatic.grantReady p pick short v then bad "depth mutation"

private def limited : Machine.Tape emptyObs := fun i site =>
  if i == 1 then
    let r : Host.Reply := ⟨1,49 :: List.replicate 7 0⟩
    if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs site.call site.initial
  else inputsAt 7 i site

def main (args : List String) : IO Unit := do
  let [file] := args | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := Transcript.echo bs | bad "decode"
  unless Publication.checked p Raw.EchoBudget.worker 19 && Observation.accepts p do bad "source"
  exercise p 2 17
  exercise p 4 29
  let req := HostReserve.VC.actual {root with budget := ⟨400,3⟩,fuel := 512} grant limited
  let .handoff v := Entry.Dispatch.read bs req | bad "finite handoff"
  let some setup := Publication.readSetup p req v | bad "setup"
  unless setup.cap == 1 do bad "cap"
  if Metered.Automatic.grantReady p (fun _ => grant) req v then bad "finite cap accepted"
  IO.println "Eight grant pairs matched 24 trace decisions across three minima. Six entry mutations and a finite cap were rejected."
