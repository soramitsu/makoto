import GateBytesResult
import HostHeapLifting
import HeapRecords

/-! Replay one finite certificate table. Separately test the extra
    host declaration premise on every supplied canonical program. -/
open Makoto.S1 Makoto.S1.Raw.Full.Goal HostLive.Machine.VC
set_option autoImplicit false

private def failCheck {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def transfer (dir : System.FilePath) : IO Unit := do
  let read := fun file => do return (← IO.FS.readBinFile (dir / file)).data.toList
  let core ← read "core.json"
  let mut rows : List (List Cert.Bytes) := []
  for (line,i) in (← IO.FS.lines (dir / "counts")).toList.zipIdx do
    let some count := line.toNat? | failCheck "invalid count"
    let mut row := []
    for j in [:count] do
      row := row ++ [← read s!"{i}.{j}.cert"]
    rows := rows ++ [row]
  let some p := Finite.verifyFiles core rows | failCheck "refused transfer table"
  unless HostReserve.Bridge.absent p do failCheck "unsupported transfer allocation"
  let some qs := p.examples.mapM (ExampleGoals.questions p) | failCheck "missing example"
  for e in p.examples do
    if ExampleGoals.Scalar.check p {e with positive := !e.positive} then failCheck "reversed example"
  let some i := rows.findIdx? (fun row => !row.isEmpty) | failCheck "expected receipts"
  let some (first :: rest) := rows[i]? | failCheck "missing receipt"
  for bad in [rest,first :: first :: rest,(first ++ [0]) :: rest] do
    if (Finite.verifyFiles core (rows.set i bad)).isSome then failCheck "changed receipt"
  if (Finite.verifyFiles (core ++ [0]) rows).isSome ||
      (Finite.verifyFiles core (rows.drop 1)).isSome ||
      (Finite.verifyFiles core (rows ++ [[]])).isSome then failCheck "changed Core or row count"
  IO.println s!"{p.package} {p.fns.length} {rows.flatten.length} {qs.flatten.length} {6 + p.examples.length}"

private def observation : HostLive.Machine.Obs := fun _ _ => List.replicate 96 31

private def tape (r : Host.Reply) : HostLive.Machine.Tape observation := fun _ a =>
  if h : Host.Admitted observation a.call a.initial r then ⟨r,h⟩
  else Host.fallback observation a.call a.initial

private def exercise (bs : List UInt8) (p q : Schema.Program) : IO Nat := do
  let world := Effects.World.finite [some 9]
  let mut runs := 0
  if p.package == "gate" then
    unless GateRaw.Entry.verify bs do failCheck "gate receipt"
    for prog in [p,q] do
      for yes in [false,true] do
        let req : HostReserve.VC.Input := ⟨6,[],⟨160,3⟩,220,12,world,Raw.Full.Calls.noInput⟩
        let .success out := HostReserve.enter prog
          (HostReserve.VC.actual req (fun _ => yes) (tape ⟨0,[23]⟩)) | failCheck "gate return"
        unless out.value == Raw.Full.number 0 .U8 && out.memory.next == 12 &&
            out.memory.stock == List.range' 1 220 && out.memory.host.world.history == [.rand] &&
            out.history.all (fun s => s.next == 12 && s.stock == out.memory.stock) do
          failCheck "gate effects"
        let .rejected .limit _ _ := HostReserve.enter prog
          (HostReserve.VC.actual req (fun _ => yes) (tape ⟨0,[0]⟩)) | failCheck "gate waiting"
        runs := runs + 2
  if p.package == "crypto" then
    unless HostPrefix.Specification.checkBytes bs do failCheck "crypto contract"
    let args := HostPrefix.values [8] [1,2,3,4] [9] (List.replicate 97 7)
    for prog in [p,q] do
      for yes in [false,true] do
        let req : HostReserve.VC.Input := ⟨7,args,HostPrefix.budget,2,5,world,Raw.Full.Calls.noInput⟩
        for (status,b) in [(-4095,32),(96,31),(96,29)] do
          let .success out := HostReserve.enter prog
            (HostReserve.VC.actual req (fun _ => yes) (tape ⟨status,List.replicate 96 b⟩))
            | failCheck "prefix return"
          let expected := if status == 96 && b != 31 then -1 else status
          unless out.value == Raw.Full.number expected .I64 && out.memory.next == 5 &&
              out.memory.stock == [1,2] && out.memory.host.world.history.isEmpty &&
              out.history.all (fun s => s.next == 5 && s.stock == out.memory.stock) do
            failCheck "prefix effects"
          runs := runs + 1
  return runs

def main (args : List String) : IO Unit := do
  let folder :: paths := args | failCheck "expected receipt directory and Core paths"
  transfer folder
  let mut hosts := 0
  let mut bodies := 0
  let mut allocs := 0
  let mut runs := 0
  for path in paths do
    let bytes := (← IO.FS.readBinFile path).data.toList
    let some p := GateRaw.Release.decode bytes | failCheck s!"cannot read {path}"
    unless NoHostBodies p do failCheck s!"host with a body in {path}"
    unless HostReserve.Bridge.absent p do failCheck s!"unsupported allocation in {path}"
    unless HostReserve.Bridge.ready bytes do failCheck "allocator declaration"
    let mut augmented := p
    for op in [Schema.HeapOp.BoxTryNew,.VecTryReserve] do
      let some record := Heap.Contracts.record (.Int .U8) "u8" op | failCheck "heap record"
      let bad := {p with fns := p.fns ++ [{record with body := some []}]}
      if HostReserve.Bridge.declarations bad then failCheck s!"missed allocation body in {path}"
      augmented := {augmented with fns := augmented.fns ++ [record]}
      if HostReserve.Bridge.absent augmented || !HostReserve.Bridge.declarations augmented then
        failCheck s!"wrong allocator classification in {path}"
      allocs := allocs + 1
    runs := runs + (← exercise bytes p augmented)
    for (f,i) in p.fns.zipIdx do
      if f.body.isSome then bodies := bodies + 1
      if let some (.Host _) := f.intrinsic then
        let bad := {p with fns := p.fns.set i {f with body := some []}}
        if NoHostBodies bad then failCheck s!"host body accepted at {path}/{i}"
        hosts := hosts + 1
  IO.println s!"declarations {paths.length} {bodies} {hosts} {allocs} {runs}"
