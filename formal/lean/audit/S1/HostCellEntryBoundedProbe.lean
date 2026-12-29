import HostCellEntryBounded
import HostCellEntryStreams

/-! Use the decoded initialization and both constructor allocations.
    Any request beyond setup faults in this deliberately limited driver. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (grant inputsAt)
open Tasks.Selection.Terminal.Search (closed)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (s : String) : IO α := throw (IO.userError s)

def main (args : List String) : IO Unit := do
  let [file] := args | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "missing entry"
  for i in [:4] do
    let o : Heap.Oracle := fun j => if j == 0 then i % 2 == 1 else decide (i ≥ 2)
    let a := Entry.Transcript.input o (inputsAt 1)
    let driver := Mutex.Accept.Race.system p a.tape o
    let rest := Constructor.Echo.choices p {driver with dispatch := fun _ => .fault .invalid}
    let test := fun v => v == number 2 .U8
    let some f := p.fns[a.fid]? | bad "missing function"
    let some c := Raw.beginAt Raw.machine p a.fid | bad "no initial control"
    let some t := Calls.prepare p f a.args | bad "arguments"
    let run := fun test => Entry.Bounded.examine p f a rest closed test c t
    if i == 3 then
      unless run (fun _ => true) 128 == some false do bad "accepted beyond setup"
    else
      let bound := if o 0 then 38 else 35
      unless Entry.Bounded.check bs a rest closed test bound == some true do bad "rejected exit"
      unless run test (bound-1) == some false do bad "short schedule"
      unless run test 31 == some false do bad "short prelude"
      unless run (· == number 1 .U8) bound == some false do bad "changed return"
      unless (Entry.Bounded.examine p f (Entry.refuel a 31) rest closed test c t bound).isNone do
        bad "missing handoff"
      if i == 0 then
        unless (Entry.Bounded.check (bs ++ [10]) a rest closed test bound).isNone do
          bad "trailing bytes"
  IO.println "Mixed entry checked 3 complete schedules, 6 short bounds, 3 changed results, 4 invalid inputs and 1 fault."
