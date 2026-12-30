import HostGrantedCoreAll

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

def main (args : List String) : IO Unit := do
  let [dir] := args | bad "expected Windows inputs"
  let bs := (← IO.FS.readBinFile (dir ++ "/echo.json")).data.toList
  let some (p,t,ids,fid,_) := Goal.Carriers.Live.windows bs | bad "Core replay"
  unless fid == 10 && ids == [10] &&
      (Transcript.ServiceRows.Discharged.published t).length == 233 do bad "service packet"
  let tape := inputsAt 7
  let input := {root with budget := ⟨400,2⟩,next := 17,fuel := 512}
  let .handoff first := Entry.Dispatch.read bs (HostReserve.VC.actual input grant tape)
    | bad "first handoff"
  let initial := {input with budget := ⟨first.ctrl.ticks + 2,2⟩}
  for caller in [true,false] do
    let req := HostReserve.VC.actual initial (fun j => j == 17 && caller) tape
    let .handoff v := Entry.Dispatch.read bs req | bad "metered handoff"
    for renewal in [true,false] do
      let pick := fun (_ : HostReserve.VC.Input) j => j == 1 && renewal
      let expected := caller && renewal
      unless Metered.CoreOnly.enough req pick v == expected do bad "grant answer"
      for slice in [19,24] do
        for minimum in [0,701] do
          let trace := Metered.inspect p pick minimum slice req v
          unless trace.isSome == expected do bad "wrong publication trace"
    if Metered.CoreOnly.enough {req with fid := 9} (fun _ => grant) v ||
        Metered.CoreOnly.enough {req with budget := ⟨400,1⟩} (fun _ => grant) v then
      bad "entry control"
  let shallow := {initial with budget := ⟨400,0⟩}
  if let .handoff _ := Entry.Dispatch.read bs (HostReserve.VC.actual shallow grant tape) then
    bad "zero-depth handoff"
  IO.println "Echo Core proved 233 public rows. Four allocation pairs matched 16 publication traces."
  IO.println "Rejected four funding changes and a zero-depth handoff."
