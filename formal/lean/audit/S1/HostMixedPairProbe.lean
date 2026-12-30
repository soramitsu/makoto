import HostMixedPairPolicies

/-! Check successful allocations followed by a real host error.
    Both a successful second accept and a second error expose the
    original grant-only service at its seventh dispatch. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open HostReserve.VC.Package.Echo.Parent (root emptyObs inputsAt)
open Coverage.Transcript.Startup
open Offset.Answers
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo first accept " ++ msg))

private def tape (fd first second : Int) : Machine.Tape emptyObs :=
  fun i site => inputsAt (if i == 2 then fd else if i == 3 then first else second) i site

private def grants : Profiles.Policy := fun _ _ => true

private def negative (p : Schema.Program) (r : Entry.Transcript.Report emptyObs)
    (second : Int) : IO Unit := do
  let rs := tape 1 (-4095) second
  let a := Offset.packet grants 32 rs
  let some (x,left,right) := Prefix.review p r 1 grants 32 rs | bad "retry witness"
  unless left == -4095 && right == second && x.parent.ctrl.ticks == 38 &&
    x.parent.data.next == 2 && (Growth.admission p x.parent).isNone do bad "state"
  let some (.shared (.mutex 1)) := x.parent.aux 12 | bad "mutex"
  let some (.shared (.atomic 2)) := x.parent.aux 17 | bad "counter"
  for (floor,slice) in [(38,1),(57,5),(128,32)] do
    let m := Clock.renew p a floor slice root.budget
    let cap := threshold p a.budget.depth a.oracle m 7 (Clock.pool x.initial) x.initial
    unless cap.isNone do bad "false threshold"
    for grantsFirst in [true,false] do
      for grantsSecond in [true,false] do
        let pick := fun (_ : HostReserve.VC.Input) (j : Nat) =>
          if j == 0 then grantsFirst else grantsSecond
        let ref := Offset.packet pick 32 rs
        let policy := Prefix.forcedService p a ref floor slice root.budget
        let some (.fault .invalid) := execute policy (Tasks.initial 10 x.initial)
          (List.replicate 7 (1,false)) | bad "policy bypass"
        pure ()
    for i in [29,30,34,35] do
      let u := fun j => if j == 0 then decide (29 < i) else decide (34 < i)
      let run := alternate p a floor slice root.budget i u
      let some (.running pool) := execute run (Tasks.initial 10 x.initial)
        (List.replicate 6 (1,false)) | bad "six dispatches"
      let some (.live 10 q) := pool.tasks.read 1 | bad "missing parent"
      unless q.ctrl.ticks == 38 && q.data.next == 2 && pool.cells.next == 3 do bad "pair"
      let some (.fault .invalid) := execute run (.running pool) [(1,false)] | bad "seventh dispatch"
      let .fault .invalid := Offset.advance run 7 (Clock.pool x.initial) x.initial |
        bad "changed result"
      pure ()

def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,r) := Entry.Transcript.listen bs 1 | bad "listener"
  unless Coverage.Transcript.Startup.check p && Coverage.Transcript.entryShape p do bad "entry"
  for second in [(1 : Int),-1] do negative p r second
  unless (Prefix.review p r 1 grants 32 (tape 1 3 1)).isNone do bad "grant as retry"
  unless (Prefix.review p r 1 grants 32 (tape 2 (-4095) 1)).isNone do bad "changed listener"
  unless (Prefix.review p r 1 grants 31 (tape 1 (-4095) 1)).isNone do bad "short fuel"
  for deny in [0,1] do
    let pick := fun (_ : HostReserve.VC.Input) j => j != deny
    unless (Prefix.review p r 1 pick 32 (tape 1 (-4095) 1)).isNone do bad "false allocation"
  IO.println ("Echo checked 2 first-accept retries, 6 unrestricted prefixes and 24 original " ++
    "grant-only faults after 6 dispatches. Matched 24 policy overrides and rejected 5 changed inputs.")
