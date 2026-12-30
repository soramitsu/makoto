import HostMixedRefusedProof

/-! Read the actual handoff and both option calls. Compute the
    first successful clock of each refused path, remove the mutex
    before atomic cleanup and test the unchanged limit at tick 56. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open HostReserve.VC.Package.Echo.Parent (root emptyObs inputsAt)
open Coverage.Transcript.Startup
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo complement " ++ msg))


private def check (p : Schema.Program) (a : HostBox.Request emptyObs) (q : Mutex.Start)
    (id last : Nat) (kind : Tasks.Kind) : IO Unit := do
  let b := (Entry.recap a 38).budget
  let some d := make p b q | bad "constructor"
  let v := registered p b q d id
  let some w := wrapper p b v | bad "wrapper"
  let y := Offset.Answers.flipped p b a.oracle v w
  let some (.optional none) := y.aux (optionSlot kind) | bad "option"
  let some (t,some code) := unwrap p b y kind | bad "refused switch"
  unless code == number 2 .U8 && t.ctrl.ticks == last &&
    (t.aux 12).isNone && (t.aux (optionSlot kind)).isNone && t.data.next == q.data.next+1 do
    bad s!"exit at {last}"
  let run := fun n => Clock.checkedMachine p (Entry.recap a n) root.budget
  let .fault .limit := (run (last-1)).dispatch y | bad s!"short at {last}"
  let .ret exitCode := (run last).dispatch y | bad s!"exact at {last}"
  unless exitCode == code do bad "return value"
  if id == 2 then
    let some (.shared (.mutex 1)) := y.aux 12 | bad "missing prior lock"
    let lost := {y with aux := setSlot y.aux 12 none}
    let .fault .invalid := (run 38).dispatch lost | bad "lost lock accepted"
    pure ()

private def alternative (p : Schema.Program) (a : HostBox.Request emptyObs) (s : Clock.Setup)
    (floor slice i : Nat) (left right : Bool) : IO Unit := do
  let u := fun j => if j == 21 then left else if j == 22 then right else false
  let m := Offset.Answers.alternate p a floor slice root.budget i u
  let start := Clock.pool s.initial
  let out := Offset.advance m 7 start s.initial
  let first := i > 29 && !left
  let second := i > 34 && !right
  let turns := if first then 3 else if second then 6 else 7
  let some actual := execute m (.running start) (List.replicate turns (1,false)) |
    bad s!"schedule {i} {left} {right}"
  for result in [out,actual] do
    if first || second then
      let .exit code := result | bad "visible mismatch"
      unless code == number 2 .U8 do bad "mismatch status"
    else if max floor (38+slice) < 57 then
      let .fault .limit := result | bad "launch deadline"
      pure ()
    else
      let .running pool := result | bad "matched answers"
      let some (.live 10 v) := pool.tasks.read 1 | bad "parent"
      unless v.data.next == 23 && v.ctrl.ticks == 57 && pool.cells.next == 3 do
        bad "changed launch"

def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let a := HostReserve.VC.actual {root with next := 21} (fun _ => true) (inputsAt 1)
  let some (p,s) := Clock.setup bs a | bad "setup"
  check p a s.initial 1 32 .mutex
  check p a s.middle 2 38 .atomic
  for floor in [38,56,57] do
    let m := Clock.renew p a floor 1 root.budget
    let pool := Clock.pool s.initial
    unless (Offset.Answers.threshold p a.budget.depth a.oracle m 7 pool s.initial).isNone do
      bad s!"unexpected threshold at {floor}"
    let out := Offset.advance m 7 pool s.initial
    if floor < 57 then
      let .fault .limit := out | bad s!"short launch {floor}"
      pure ()
    else
      let .running run := out | bad "launch"
      let some (.live 10 v) := run.tasks.read 1 | bad "parent"
      unless v.data.next == 23 && v.ctrl.ticks == 57 do bad "clock or cursor"
  for (floor,slice) in [(38,1),(38,19),(57,1)] do
    for i in [0,29,30,34,35,100003] do
      for left in [false,true] do
        for right in [false,true] do
          alternative p a s floor slice i left right
  IO.println ("Echo returned U8 2 at ticks 32 and 38, including atomic cleanup. " ++
    "Checked 3 unrestricted thresholds, 4 limit faults, one missing lock and launch at tick 57. " ++
    "Matched 72 alternative schedules with 30 denials, 14 limits and 28 launches.")
