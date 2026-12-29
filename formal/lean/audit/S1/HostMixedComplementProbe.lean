import HostMixedUnresolved

/-! Alter one allocation answer before the first spawn. At a short
    entry ceiling the outer wrapper may delegate to the renewed driver.
    Only a wrapper that actually reads the mutated answer can diverge. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open HostReserve.VC.Package.Echo.Parent (root emptyObs inputsAt grant)
open Coverage.Transcript.Startup
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo allocator " ++ msg))

private def expectLaunch (m : Mutex.Machine) (q : Mutex.Start) : IO Unit := do
  let .running r := Offset.advance m 7 (Clock.pool q) q | bad "lost launch"
  let some (.live 10 u) := r.tasks.read 1 | bad "lost parent"
  unless u.data.next == 2 && u.ctrl.ticks == 57 && r.tasks.next == 2 do bad "launch frame"
  let .spawn 14 _ _ := m.dispatch u | bad "no worker offer"

private def check (p : Schema.Program) (n index : Nat) : IO Unit := do
  let alternative := fun i => i != index
  let x := Coverage.Transcript.Startup.input 0 32 n
  let req := HostReserve.VC.actual x alternative (inputsAt 1)
  let .handoff q := Entry.Dispatch.start p req | bad "no handoff"
  let rest := Clock.renew p {req with oracle := grant} 64 32 root.budget
  let main := Constructor.machine p req.budget grant rest
  let other := Constructor.machine p req.budget alternative rest
  if index == 2 then
    expectLaunch other q
    return
  let turns := if index == 0 then 1 else 4
  let .running r := Offset.advance other turns (Clock.pool q) q | bad "missing read"
  let some (.live 10 u) := r.tasks.read 1 | bad "missing wrapper"
  unless u.data.next == index && u.ctrl.ticks == 29+5*index do bad "allocation index"
  if n ≤ u.ctrl.ticks then
    if (Constructor.wrapper p req.budget u).isSome then bad "unpaid outer read"
    expectLaunch other q
    return
  let some w := Constructor.wrapper p req.budget u | bad "missed outer read"
  unless Offset.Answers.finished p req.budget grant rest u w do bad "missed refusal exit"
  if Offset.Answers.finished p req.budget alternative rest u w then bad "hid an accepted allocation"
  let short := Clock.checkedTail p (Entry.recap req (u.ctrl.ticks+1)) root.budget
  if Offset.Answers.finished p req.budget grant short u w then bad "hid a clock fault"
  let .next granted := main.dispatch u | bad "lost grant"
  let .next refused := other.dispatch u | bad "lost denial"
  let some (.optional (some _)) := granted.aux w.site.dst | bad "missing allocation"
  let some (.optional none) := refused.aux w.site.dst | bad "denial became a grant"
  unless granted.data.next == index+1 && refused.data.next == index+1 do bad "cursor"
  let .exit v := Offset.advance other 1 (r.resume 1 10 refused) refused | bad "missing exit"
  let some (.exit full) := execute other (Tasks.initial 10 q) (List.replicate (turns+2) (1,false))
    | bad "full schedule"
  unless full == v && v == number 2 .U8 do bad "denial status"
  expectLaunch main q

def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,_) := Entry.Transcript.listen bs 1 | bad "source transcript"
  for n in [29,30,34,35,128] do
    for index in [0,1,2] do check p n index
  IO.println ("Echo compared 15 allocator mutations. Checked 6 divergent refusal exits, " ++
    "4 delegated wrappers and 5 unused answers. Retained 6 live and 6 faulting alternatives.")
