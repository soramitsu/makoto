import HostTaskRoundStopped

/-! Keep a failed callback reserve distinct from a real step abort.
    Replay at the original depth with exactly one additional tick. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC.Package.Echo.Parent (root)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo worker retry " ++ msg))

def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let b := root.budget
  let big := {b with steps := 65}
  let a := Rounds.byteInput
  let some (p,t,item) := Rounds.firstStop bs b big | bad "no selected clock abort"
  let (w,z,out,y,last) := item
  unless b.steps == 64 && b.depth == 3 && w.ctrl.ticks == 1 && w.ctrl.live.fid == 7 &&
      w.data.host.world.history.length == 4 && out.world.history.length == 6 &&
      z.ticks == 64 && z.live.fid == 7 && y.ticks == 65 && last.world.history.length == 6 do
    bad "source or clock"
  let .abort .steps := (Raw.step Raw.machine p b {} z).status | bad "not an instruction limit"
  let .fault .invalid := (Rounds.scheduled p a b).dispatch w | bad "original verdict"
  let wrong := {w with aux := setSlot w.aux 1 (some (.shared (.mutex 3)))}
  unless (Rounds.selectedStop p a b big t 1).isNone &&
      (Rounds.selectedStop p a b big t 3).isNone &&
      (Rounds.selectedStop p a b big (t.resume 2 7 w) 2).isNone &&
      (Rounds.selectedStop p a b big (t.resume 2 14 wrong) 2).isNone do
    bad "selection or handle"
  unless (restart p b b w).isNone && (restart p b {big with depth := 4} w).isNone &&
      (restart p b big {w with data.host.calls.live.fid := 14}).isNone do
    bad "unchanged time, changed depth or invalid memory"
  let reserve := {b with steps := 106}
  let some u := Rounds.runToWorker p reserve | bad "reserve setup"
  let some (.live 14 v) := u.tasks.read 2 | bad "reserve row"
  let .fault .invalid := (Rounds.scheduled p a reserve).dispatch v | bad "reserve verdict"
  let some (.lock n) := Mutex.Accept.Continuous.locate p reserve v | bad "missed lock"
  unless (Mutex.Accept.Continuous.inspect p reserve n v).isNone &&
      (Rounds.selectedStop p a reserve {reserve with steps := 107} u 2).isNone do
    bad "mistook failed lock check for a clock abort"
  if (Rounds.firstStop [0] b big).isSome then bad "malformed bytes"
  IO.println "Echo worker 2 exhausted 64 steps and replayed to 65 at depth 3. Kept the scheduler fault and refused wrong rows, invalid frames, changed depth and an unspent lock refusal."
