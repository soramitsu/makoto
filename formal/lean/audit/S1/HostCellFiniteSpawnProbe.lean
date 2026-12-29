import HostCellFiniteBytes
open Makoto.S1 Schema Raw Full Goal HostLive StaticFlow CellStep Mutex
open HostReserve.VC.Package.Echo.Parent
open Mutex.Accept
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxRecDepth 8192

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "path")
  let bytes := (← IO.FS.readBinFile file).data.toList
  let some (p,s,z,child) := Finite.check bytes | throw (IO.userError "finite spawn")
  let some (f,_,q) := Finite.begin p | throw (IO.userError "parent entry")
  let some (h,a,_) := Finite.acceptOne p f q | throw (IO.userError "first accept")
  let some (v,c) := Finite.launch p (s.success grant) | throw (IO.userError "launch")
  let some w := Child.enter p Finite.budget c | throw (IO.userError "service entry")
  unless h.ctrl.ticks == 92 && a.ctrl.ticks == 105 && z.ctrl.ticks == 110 &&
    v.ctrl.ticks == 110 && child.ctrl.live.fid == 14 && c.ctrl.live.fid == 14 &&
    w.ctrl.live.fid == 7 && w.ctrl.ticks == 1 &&
    (CellStep.store c).locals[3]? == some (number 1 .U64) &&
    (CellStep.store w).locals[3]? == some (number 1 .U64) &&
    (CellStep.store w).locals[0]? == some (number 1 .I64) do
    throw (IO.userError "finite worker arguments")
  IO.println "Echo finite spawn: task 1, poll 92, accept 105, spawn 110, worker 14 -> 7 at tick 1."
  for i in [31,32,33,34,35] do
    let t := {a with aux := setSlot a.aux i (some (Makoto.S1.Value.num .u64 1))}
    if (Finite.capture p t).isSome then throw (IO.userError "busy launch slot")
  let sch := {Finite.scheduler with id := 2}
  let some changed := Finite.identify p sch q | throw (IO.userError "id")
  let some header := runPathAt Finite.budget p f Finite.seedSites changed
    | throw (IO.userError "changed header")
  unless (CellStep.store header).locals[21]? == some (number 2 .U64) &&
    !Finite.slots header 0 do throw (IO.userError "fixed task identifier")
  for i in [:Finite.readSites.length] do
    let path := Finite.readSites.set i 1000
    if (runPathAt Finite.budget p f path h).isSome then throw (IO.userError "site mutation")
  IO.println "Echo finite spawn: tracked task 2 and rejected 5 busy slots and 17 changed sites."
