import HostMixedInstalled

/-! Use the semantics for the checked clock driver from the shared
    copy through worker dispatch and an actual counter update. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open HostReserve.VC.Package.Echo.Parent (root emptyObs inputsAt)
open Coverage.Transcript.Startup.Profiles (selected service atStep)
open Coverage.Transcript.Startup.Guard (launch)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo checked suffix " ++ msg))

private def advance (m : Mutex.Machine) (t : Mutex.Table)
    (i : Nat) (grant : Bool := false) : IO Mutex.Table := do
  let some (.running u) := execute m (.running t) [(i,grant)] | bad s!"turn {i}"
  return u

def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let a := {Clock.input with next := 17, fuel := 41, input := fun _ => some 7}
  let pick : Coverage.Transcript.Startup.Profiles.Policy :=
    fun x i => x.next ≤ i && i < x.next + x.fuel && x.budget.steps == 0
  let packet := fun x => HostReserve.VC.actual x (selected pick x)
    (fun n site => inputsAt (if n == 2 then 1 else 123) n site)
  let some (p,s) := Clock.setup bs (packet a) | bad "offset setup"
  unless s.parent.data.next == 19 do bad "cursor"
  let m := service pick p (atStep a 128) 57 root.budget .fixed
  let some (.fault .invalid) := execute m (.running (launch s)) [(1,true)] | bad "offset offer"
  let a := {a with next := 0}
  let some (p,s) := Clock.setup bs (packet a) | bad "setup"
  unless s.parent.data.next == 2 do bad "root cursor"
  unless p.package == "echo" && HostReserve.VC.Package.Echo.Entrants.check p do bad "declarations"
  let start := launch s
  unless Tasks.Selection.readCell start 1 .mutex 2 == some (EchoLock.stats 0 0) &&
    Tasks.Selection.readCell start 2 .atomic 3 == some (EchoCounter.word 0) do bad "payloads"
  for n in [0,57,58,59,60,61] do
    let exhausted := service pick p (atStep a n) 57 root.budget .fixed
    for allow in [false,true] do
      let some (.fault .limit) := execute exhausted (.running start) [(1,allow)] |
        bad s!"spent launch at {n}"
  for n in [62,64,128] do
    let m := service pick p (atStep a n) 57 root.budget .fixed
    let denied ← advance m start 1 false
    if (execute m (.running denied) [(2,false)]).isSome then bad "denied worker"
    let granted ← advance m start 1 true
    let some (.live 14 child) := granted.tasks.read 2 | bad "missing worker"
    let some (.shared (.mutex 1)) := child.aux 1 | bad "wrong mutex"
    if (execute m (.running granted) [(3,false)]).isSome then bad "unissued worker"
    let entered ← advance m granted 2
    let some (.live 14 w) := entered.tasks.read 2 | bad "lost worker"
    let .atomic 2 3 _ := m.dispatch w | bad "expected atomic turn"
    if (execute m (.running (entered.replaceCell 2 none)) [(2,false)]).isSome then
      bad "missing counter accepted"
    let counted ← advance m entered 2
    unless Tasks.Selection.readCell counted 2 .atomic 3 == some (EchoCounter.word 1) &&
        Tasks.Selection.readCell counted 1 .mutex 2 == some (EchoLock.stats 0 0) do bad "update"
  IO.println "Echo checked 3 worker launches and counter updates. Retained 1 offset fault and 12 clock faults and rejected 9 invalid selections."
