import HostTaskRoundClockBridge

/-! Reproduce the earlier faults and overlong batches before checking
    shorter and exact clocks on the same decoded Echo program. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo constructor clock " ++ msg))

private def inputAt (steps grants : Nat) : HostBox.Request emptyObs :=
  {Clock.packet with oracle := fun i => decide (i < grants),budget := {root.budget with steps}}

private def parent (p : Schema.Program) (a : HostBox.Request emptyObs) (count : Nat) :
    IO (Mutex.Table × Mutex.Start) := do
  let .handoff q := Entry.Dispatch.start p a | bad "missing handoff"
  let m := Clock.checkedMachine p a root.budget
  let some (.running r) := execute m (Tasks.initial 10 q) (List.replicate count (1,false))
    | bad s!"short execution at {a.budget.steps}"
  let some (.live 10 u) := r.tasks.read 1 | bad "missing parent"
  unless u.ctrl.ticks ≤ a.budget.steps do bad "advanced past deadline"
  return (r,u)

private def cutoff (p : Schema.Program) (steps grants count tick stop : Nat) : IO Unit := do
  let a := inputAt steps grants
  let (r,u) ← parent p a count
  unless u.ctrl.ticks == tick do bad s!"wrong cut at {steps}"
  let old := (Rounds.workerTail p a root.budget).dispatch u
  match Clock.classify p a.budget u old with
  | .exhausted =>
    unless stop == 0 && spent Raw.machine a.budget u.ctrl do bad "unexpected spent state"
  | .overrun last =>
    unless stop == last && steps < last && !spent Raw.machine a.budget u.ctrl do bad "wrong batch"
  | .proceed _ => bad "missing clock diagnosis"
  let m := Clock.checkedMachine p a root.budget
  let some (.fault .limit) := execute m (.running r) [(1,false)] | bad "wrong fault"
  if (execute m (.running r) [(1,false),(1,false)]).isSome then bad "step after limit"

private def denied (p : Schema.Program) (steps grants count : Nat) : IO Unit := do
  let a := inputAt steps grants
  let (r,_) ← parent p a count
  let m := Clock.checkedMachine p a root.budget
  let some (.exit v) := execute m (.running r) [(1,false)] | bad "missing allocation rejection"
  unless v == number 2 .U8 do bad "wrong rejection code"

private def malformed (p : Schema.Program) (v : Mutex.Start) : IO Unit := do
  let m := Clock.checkedMachine p Clock.packet root.budget
  let broken := {v with aux := fun _ => none}
  if Clock.publication p Clock.input.budget broken then bad "accepted missing handle"
  let .fault .invalid := m.dispatch broken | bad "masked bad handle"
  let a := inputAt 30 2
  let (_,u) ← parent p a 2
  let bogus := {u with aux := setSlot u.aux 9 (some (.atomic 1))}
  let .fault .invalid := (Clock.checkedMachine p a root.budget).dispatch bogus
    | bad "masked malformed option"
  let .next z := (Rounds.scheduled p a root.budget).dispatch u | bad "lost old overrun"
  unless z.ctrl.ticks == 33 do bad "changed old overrun"

def main (args : List String) : IO Unit := do
  let [path] := args.filter (·.endsWith "echo.json") | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some (p,q,d) := Rounds.timedEntry bs | bad "missing constructor cutoff"
  if (Clock.inspect (bs ++ [0])).isSome then bad "trailing byte"
  let u := Clock.after p q d
  let old := Rounds.scheduled p Clock.packet root.budget
  let some (.fault .invalid) := execute old (Tasks.initial 10 q) [(1,false),(1,false)]
    | bad "missing original fault"
  malformed p u
  let .ordinary (.rejected .limit ..) := Entry.Dispatch.start p (inputAt 28 2)
    | bad "ordinary limit"
  for (steps,count,tick,stop) in [(29,1,29,0),(30,2,30,0),(31,2,30,33),(32,2,30,33),
      (33,3,33,0),(34,4,34,0),(35,5,35,0),(36,5,35,38),(37,5,35,38),
      (38,6,38,0),(39,6,38,57),(56,6,38,57)] do
    cutoff p steps 2 count tick stop
  cutoff p 31 0 2 30 32
  denied p 32 0 2
  cutoff p 37 1 5 35 38
  denied p 38 1 5
  let (_,afterAccept) ← parent p (inputAt 57 2) 7
  unless afterAccept.ctrl.ticks == 57 do bad "exact accept clock"
  IO.println ("Echo constructor clock matched the declaration transcript, 1 ordinary limit, 6 spent states, " ++
    "8 overlong batches, 2 exact denials and 1 exact accept. " ++
    "Reproduced 2 old defects and rejected 3 malformed inputs.")
