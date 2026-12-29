import HostMixedSelected

/-! Compare the selected continuation at both exact clock thresholds,
    including the unused host tape and allocation cursor. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.Startup
open Entry.Transcript
open HostReserve.VC.Package.Echo.Parent (emptyObs inputsAt)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo listener " ++ msg))

private def tape (fd : Int) : Machine.Tape emptyObs := fun n site =>
  if n < 3 then inputsAt fd n site else inputsAt 71 n site

def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,s) := Entry.inspect bs | bad "setup"
  let some f := p.fns[10]? | bad "caller"
  let some t := Calls.prepare p f [] | bad "preparation"
  unless p.package == "echo" && check p do bad "first call"
  for fd in [-1,1] do
    let some r := capture p (trial fd) | bad "capture"
    unless approved fd r && !approved (fd+1) r do bad "descriptor"
    let [_,_,(site,_)] := r.log | bad "transcript"
    for n in [turns fd - 1,turns fd] do
      for m in [allowance fd - 1,allowance fd] do
        let req := HostReserve.VC.actual (input 17 n m) (fun _ => false) (tape fd)
        let event := Entry.Dispatch.start p req
        if n < turns fd || m < allowance fd then
          let .ordinary (.rejected .limit ..) := event | bad "clock"
        else if fd < 0 then
          let .ordinary (.success answer) := event | bad "early return"
          unless answer.value == number 1 .U8 do bad "exit"
        else
          let .handoff q := event | bad "scheduler handoff"
          let expected := checkpoint r (tape fd) 17 n m (fun _ => false) f t
          let look := fun x : Node emptyObs =>
            (x.ctrl.ticks,x.data.next,x.data.stock,x.data.host.world.history.length,
              (x.data.host.tape 0 site).val.status)
          unless look q == look expected && q.data.next == 17 && q.data.stock.length == n &&
              (q.data.host.tape 0 site).val.status == 71 do bad "saved continuation"
  for mu in [false,true] do
    for atomic in [false,true] do
      let o : Heap.Oracle := fun i => if i == 0 then mu else if i == 1 then atomic else false
      let m := selectedRun p rootRequest.budget o
      let n := if !mu then 2 else if !atomic then 5 else 6
      let some (.running table) := Coverage.execute m (.running s.firstPool)
        (List.replicate n (1,false)) | bad "setup turns"
      let some (.live 10 q) := table.tasks.read 1 | bad "missing parent"
      if (Coverage.execute m (.running table) [(2,false)]).isSome then bad "absent task"
      unless Tasks.Selection.readCell table 1 .mutex 2 == some (EchoLock.stats 0 0) do bad "mutex"
      if mu then
        unless Tasks.Selection.readCell table 2 .atomic 3 == some (EchoCounter.word 0) do bad "counter"
      if mu && atomic then
        let some (.live 10 target) := (s.finished o).tasks.read 1 | bad "continuation"
        unless q.ctrl.ticks == target.ctrl.ticks && q.data.next == 2 do bad "target"
        let some (.running _) := Coverage.execute m (.running table) [(1,false)] | bad "stuck"
      else
        let .ret value := m.dispatch q | bad "denial"
        unless value == number 2 .U8 do bad "denied status"
  IO.println "Echo replayed 6 clock cutoffs, 1 early return, 1 checkpoint and all 4 setup allocations. Refused 2 descriptor changes and 4 absent-task selections."
