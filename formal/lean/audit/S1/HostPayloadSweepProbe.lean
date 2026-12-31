import HostPayloadSettled
import HostPayloadRetire
import HostPayloadAbandoned
import HostCellEntryStreams

/-! The drop order is checked independently of the scheduling order.
    Echo's two wrapper requests move unit payloads into the projected
    table. The real allocation cursor selects the edge and the original
    oracle supplies its response. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (inputsAt emptyObs)
open Tasks.Selection.Terminal.Search
open SharedHeap.Schedule.Payload SharedHeap.Schedule.Lifetime
namespace Assess
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (s : String) : IO α := throw (IO.userError s)

private abbrev Pool := Tasks.Pool (Node emptyObs) Raw.Full.Value
private def cursor (r : Pool) : Nat :=
  match r.tasks.read 1 with
  | some (.live _ q) => q.data.next
  | _ => 0

private def rules : Sweep.Policy (Node emptyObs) Raw.Full.Value where
  view := Mutex.Lifetime.owners (100 + ·)
  read _ := []
  changes r z :=
    match cursor r,cursor z with
    | 0,1 => [.allocate 9 (.Move 0)]
    | 1,2 => [.bind 9 12,.allocate 14 (.Move 1)]
    | _,_ => []
  release j cell :=
    match j,cell.kind with
    | 1,.mutex | 2,.atomic => true
    | _,_ => false

private def fresh : SharedHeap.State :=
  ⟨⟨⟨[Raw.Full.unit,Raw.Full.unit] ++ List.replicate 16 Raw.Full.empty,[],[]⟩,0,[101,102]⟩,[]⟩

private def orders : List Nat → List (List Nat)
  | [] => [[]]
  | i::is => (orders is).flatMap fun xs =>
      (List.range (xs.length+1)).map fun j => xs.take j ++ i :: xs.drop j

private def aliases : IO Unit := do
  let s : SharedHeap.State :=
    ⟨⟨⟨List.replicate 9 Raw.Full.empty,[80],[]⟩,7,[90]⟩,
      [.active 2 [] ⟨40,boxed 41 Raw.Full.unit⟩,.pending 5 (some ⟨50,boxed 51 Raw.Full.unit⟩),
       .pending 8 none]⟩
  let changes : List Sweep.Change := [.clone 2 6,.move 6 3,.clone 3 4]
  let some t := Sweep.applyAll (fun _ => true) s changes | bad "clone sequence"
  if (Sweep.applyAll (fun _ => true) s [.clone 8 6]).isSome then bad "absent handle"
  if (Sweep.applyAll (fun _ => true) t [.move 3 4]).isSome then bad "overwrite"
  let paths := orders [2,3,4,5,8]
  unless paths.length == 120 && paths.eraseDups.length == 120 do bad "order coverage"
  for order in paths do
    let some u := Sweep.run t order | bad "drop sequence"
    unless u.cells.isEmpty && u.data.next == t.data.next && u.data.stock == [90] &&
        decide (u.data.store.retired.Perm [40,41,50,51,80]) do bad "lost or duplicated owner"
    let some partialRun := Sweep.run t order.tail | bad "short sequence"
    if partialRun.cells.isEmpty || (Sweep.run t (order ++ [2])).isSome then bad "invalid order"
  let basic : Sweep.Policy Abandoned.Frame Unit :=
    ⟨⟨fun _ => [],fun _ => []⟩,fun _ => [],fun _ _ => [],fun _ _ => true⟩
  let go := fun (q : Abandoned.Frame) => Sweep.check Abandoned.machine closed basic
    (fun _ => true) (fun _ => true) 3 (Tasks.initial 0 q) fresh
  unless go .publish && go .done && !(go .launch) do bad "live worker"

def main (args : List String) : IO Unit := do
  aliases
  let [file] := args | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "missing entry"
  for i in [:4] do
    let o : Heap.Oracle := fun j => if j == 0 then i % 2 == 1 else decide (i ≥ 2)
    let a := Entry.Transcript.input o (inputsAt 1)
    let driver := Mutex.Accept.Race.system p a.tape o
    let rest := Constructor.Echo.choices p {driver with dispatch := fun _ => .fault .invalid}
    let test := fun v => v == number 2 .U8
    let bound := if i == 3 then 128 else if o 0 then 38 else 35
    let some q := Entry.enter p a | bad "entry"
    let m := Constructor.machine p a.budget o rest
    let evaluate := fun (policy : Sweep.Policy _ _) oracle =>
      Sweep.check m closed policy oracle test 16 (Tasks.initial a.fid q) fresh
    unless evaluate rules o == (i != 3) do bad s!"denial {i}"
    if i != 3 then
      if evaluate {rules with release := fun _ _ => false} o then bad "unchecked cells"
      if evaluate rules (fun j => !(o j)) then bad "oracle mismatch"
    if i == 1 then
      unless Entry.Bounded.Settlement.check bs a rest closed rules fresh test bound == some true do
        bad "Core settlement"
  IO.println "Checked 120 drop orders, an abandoned worker, both denial sites, changed allocation responses and missing release permissions."

end Assess

def main := Assess.main
