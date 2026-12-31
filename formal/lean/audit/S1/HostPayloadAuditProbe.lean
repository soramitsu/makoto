import HostPayloadRetire
import HostPayloadAbandoned
import HostPayloadExchange
import HostCellEntryStreams

/-! Check both launch responses with shared payloads, then compare
    the result-only and reclamation checks at the Echo handoff. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (inputsAt emptyObs)
open Tasks.Selection.Terminal.Search
open SharedHeap.Schedule.Payload
namespace Assess
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (s : String) : IO α := throw (IO.userError s)

private def exchange : IO Unit := do
  let samples : List (List Nat) := [[],[4],[4,4],[1,2,1]]
  for xs in samples do
    for ys in samples do
      let live := Transfer.first xs ys
      let refs := xs ++ ys
      let run := SharedHeap.Schedule.Payload.Inventory.review Transfer.machine Transfer.answers Transfer.owners Transfer.read
      unless run refs (· == refs) 7 live && run refs.reverse (· == refs) 8 live do bad "permutation"
      if run refs (· == refs) 6 live || run (4::refs) (· == refs) 7 live ||
          run refs (· == 4::refs) 7 live ||
          SharedHeap.Schedule.Payload.Inventory.review Transfer.machine closed Transfer.owners Transfer.read refs (· == refs) 7 live then
        bad "short bound, count, return or missing lock"
      if !xs.isEmpty && SharedHeap.Schedule.Payload.Inventory.review Transfer.machine Transfer.answers Transfer.owners
          (fun _ => []) refs (· == refs) 7 live then bad "forgot cell"
      if !xs.isEmpty && run (xs.tail ++ ys) (· == refs) 7 live then bad "missing alias"

private abbrev Service := Tasks.Machine (Node emptyObs) Raw.Full.Value Raw.Full.Fault
private abbrev Pool := Tasks.Pool (Node emptyObs) Raw.Full.Value
private def terminal (m : Service) : Nat → Pool → IO Pool
  | 0,_ => bad "out of steps"
  | n+1,r => do
    let some [y] := turns m closed r (List.range r.tasks.next) | bad "expected one successor"
    match y with
    | .running a => terminal m n a
    | .fault _ => bad "unexpected fault"
    | .exit v =>
      unless v == number 2 .U8 do bad "setup status"
      return r

def main (args : List String) : IO Unit := do
  exchange
  for frame in [Abandoned.Frame.launch,.publish,.done] do
    unless Abandoned.ordinary frame == some true do bad "ordinary return"
    match frame with
    | .done => unless Abandoned.checked frame do bad "clean return"
    | _ => if Abandoned.checked frame then bad "abandoned slot"
  let [file] := args | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "missing entry"
  let noHandles : SharedHeap.Schedule.View (Node emptyObs) Raw.Full.Value := ⟨fun _ => [],fun _ => []⟩
  for i in [:4] do
    let o : Heap.Oracle := fun j => if j == 0 then i % 2 == 1 else decide (i ≥ 2)
    let a := Entry.Transcript.input o (inputsAt 1)
    let driver := Mutex.Accept.Race.system p a.tape o
    let rest := Constructor.Echo.choices p {driver with dispatch := fun _ => .fault .invalid}
    let test := fun v => v == number 2 .U8
    let bound := if i == 3 then 128 else if o 0 then 38 else 35
    let ask := Entry.Bounded.Reclaim.check bs a rest closed noHandles (fun _ => []) []
    let some f := p.fns[a.fid]? | bad "missing function"
    let some c := Raw.beginAt Raw.machine p a.fid | bad "initial control"
    let some t := Calls.prepare p f a.args | bad "arguments"
    let ordinary := Entry.Bounded.examine p f a rest closed test c t bound
    unless ordinary == some (i != 3) && ask test bound == some false do bad "setup boundary"
    if i != 3 then
      let some q := Entry.enter p a | bad "entry"
      let m := Constructor.machine p a.budget o rest
      let r ← terminal m 16 (SharedHeap.Schedule.Payload.start a.fid q)
      let live := (List.range r.cells.next).filter fun j => (r.cells.read j).isSome
      unless live == (if o 0 then [1,2] else [1]) do bad "published cells"
      let some x := Mutex.Lifetime.Retire.finish p (100 + ·) r | bad "drop projection"
      unless x.after.data.store.retired == (if o 0 then [101] else []) &&
          x.cells.next == r.cells.next && SharedHeap.Schedule.Payload.Inventory.vacant
            {r with cells := x.cells} do bad "residual slots"
      if (Mutex.Lifetime.Retire.finish p (100 + ·)
          {r with cells := r.cells.put 1 none}).isSome then bad "missing mutex"
  IO.println "Replayed 16 exchanges, two abandoned slots and a clean return. Checked both denial sites, three drop projections and three missing-mutex controls."

end Assess

def main := Assess.main
