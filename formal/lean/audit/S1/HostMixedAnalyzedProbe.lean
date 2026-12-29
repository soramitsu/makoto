import HostMixedAnalyzed

/-! Replay a checked setup at a nonzero allocation index. Compare
    the two complementary replies, entry bound and seven dispatches
    for zero, short, ordinary and long service clocks. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open HostReserve.VC.Package.Echo.Parent (root emptyObs inputsAt)
open Coverage.Transcript.Startup
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo setup threshold " ++ msg))


def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let a := HostReserve.VC.actual {root with next := 17,fuel := 41,input := fun _ => some 7}
    (fun i => i == 17 || i == 18) (fun n site => inputsAt (if n == 2 then 1 else 123) n site)
  let some (p,s) := Clock.setup bs a | bad "setup"
  unless Offset.Answers.inspect p && s.initial.data.next == 17 && s.launch.data.next == 19 do
    bad "entry"
  let b := Entry.recap a 38
  for i in [17,18] do
    let deny := {b with oracle := fun j => j != i}
    let q := if i == 17 then s.initial else s.middle
    let k := if i == 17 then Tasks.Kind.mutex else Tasks.Kind.atomic
    unless (Clock.install p deny q (i-16) k).isNone do bad s!"denial installed {i}"
  for (floor,slice) in [(57,0),(57,5),(64,32),(128,1)] do
    let m := Clock.renew p a floor slice root.budget
    let pool := Clock.pool s.initial
    let cap := Offset.Answers.threshold p a.budget.depth a.oracle m 7 pool s.initial
    unless cap.isNone do bad s!"unexpected threshold at {floor}/{slice}"
    for n in [29,30,34,35,100003] do
      unless Offset.Answers.scan p (Entry.recap a n).budget a.oracle m 7 pool s.initial do
        bad s!"failed entry {n}"
    let .running run := Offset.advance m 7 pool s.initial | bad "launch"
    let some (.live 10 v) := run.tasks.read 1 | bad "parent"
    unless v.data.next == 19 && v.ctrl.ticks == 57 && run.tasks.next == 2 &&
      Tasks.Selection.readCell run 2 .atomic 3 == some (EchoCounter.word 0) &&
      Tasks.Selection.readCell run 1 .mutex 2 == some (EchoLock.stats 0 0) do
      bad "clock or shared values"
  IO.println ("Echo checked 4 unrestricted entry thresholds and 20 scans from offset 17. " ++
    "Retained 2 refusals and verified both initial cells and 4 launches at tick 57.")
