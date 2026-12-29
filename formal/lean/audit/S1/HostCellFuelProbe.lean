import HostCellFuel

/-! Run the exact prefix of the checked Echo scheduler with independent
    dispatch allowances and its unchanged entry tick limit. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Mutex Accept
open HostReserve.VC.Package.Echo.Parent (root grant)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (why : String) : IO α :=
  throw (IO.userError ("Echo fuel " ++ why))

private def expectAt (p : Schema.Program) (c : Fuel.Ctrl) (xs : Fuel.Tape) (n ticks site : Nat) :
    IO Unit := do
  let some u := Fuel.replay p n c (xs.take n) | bad s!"cut at {n}"
  unless u.ticks == ticks && place machine u.live.stack == site do bad s!"cursor at {n}"
  if (Fuel.replay p (n-1) c (xs.take n)).isSome then bad s!"cut without fuel at {n}"

def main (files : List String) : IO Unit := do
  let [file] := files | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  let some (s,header,launch,z,_) := Accept.inspect p | bad "scheduler"
  let some _ := EchoParent.Launch.inspect p | bad "symbolic premises"
  unless Fuel.counted p && root.fuel == 64 && root.budget.steps == 64 do bad "entry"
  for o in [grant,fun (i : Nat) => i < 2] do
    let some (c,xs) := Fuel.tape p o s header | bad "missing advice"
    unless xs.length == 74 && c.ticks == 0 && launch.ctrl.ticks == 57 &&
        z.ctrl.ticks == 62 do bad "length"
    expectAt p c xs 31 28 12
    expectAt p c xs 43 38 25
    expectAt p c xs 53 45 33
    expectAt p c xs 64 53 45
    expectAt p c xs 69 57 50
    expectAt p c xs 74 62 55
    for n in [0,root.fuel,73] do
      if (Fuel.run p o s header n).isSome then bad s!"insufficient fuel {n}"
    for n in [74,75] do
      let some u := Fuel.run p o s header n | bad s!"sufficient fuel {n}"
      unless u.ticks == 62 && u.live.fid == 10 && place machine u.live.stack == 55 do
        bad "wrong endpoint"
    let (.running,t) := Raw.run machine p root.budget c xs | bad "raw replay"
    unless t.ticks == 62 && place machine t.live.stack == 55 do bad "unmetered endpoint"
  IO.println "Echo fuel: actions=31+12+10+16+5 cutoff=64@45:53 launch=74@55:62 oracles=2 short=18"
