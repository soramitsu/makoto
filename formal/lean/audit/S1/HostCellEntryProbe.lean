import HostCellEntryEcho

open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (grant inputsAt)

set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Constructor entry " ++ msg))

def main (args : List String) : IO Unit := do
  let [file] := args | bad "expected reviewed Echo Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,_) := Entry.inspect bs | bad "program"
  for o in [grant, fun _ => false] do
    for i in [0,17] do
      for steps in [29,64] do
        let a := {Entry.original o with budget := ⟨steps,3⟩,fuel := 32,next := i}
        let some q := Entry.enter p a | bad "missed constructor"
        unless q.data.next == i && q.data.stock.length == 32 &&
            q.ctrl.ticks == 28 && q.data.host.world.history.length == 3 &&
            Raw.Full.place Raw.machine q.ctrl.live.stack == 12 &&
            q.ctrl.saved.length == q.data.host.calls.saved.length do bad "changed handoff"
        let .rejected .invalid 12 29 := HostReserve.enter p a | bad "ordinary result"
  let a := Entry.original grant
  for v in [{a with fuel := 31},{a with budget := ⟨28,3⟩},{a with budget := ⟨64,0⟩},
      {a with tape := inputsAt (-1)},{a with fid := p.fns.length},
      {a with args := [number 0 .U8]}] do
    if (Entry.enter p v).isSome then bad "spurious constructor"
  let some g := p.fns[24]? | bad "callee"
  for h in [{g with body := some []},{g with intrinsic := none}] do
    if (Entry.enter {p with fns := p.fns.set 24 h} a).isSome then bad "changed constructor"
  IO.println "Constructor entry: 8 handoffs, 8 ordinary refusals and 8 rejected changes."
