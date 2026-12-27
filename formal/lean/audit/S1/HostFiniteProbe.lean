import GateBytesResult
import HostHeapFinite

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

def main (args : List String) : IO Unit := do
  let folder :: paths := args | failCheck "expected receipt directory and Core paths"
  transfer folder
  let mut hosts := 0
  let mut bodies := 0
  let mut allocs := 0
  for path in paths do
    let bytes := (← IO.FS.readBinFile path).data.toList
    let some p := GateRaw.Release.decode bytes | failCheck s!"cannot read {path}"
    unless NoHostBodies p do failCheck s!"host with a body in {path}"
    unless HostReserve.Bridge.absent p do failCheck s!"unsupported allocation in {path}"
    let some head := p.fns[0]? | failCheck "empty table"
    for op in [Schema.HeapOp.BoxTryNew,.VecTryReserve] do
      let bad := {p with fns := p.fns.set 0 {head with intrinsic := some (.Heap op)}}
      if HostReserve.Bridge.absent bad then failCheck s!"missed allocation in {path}"
      allocs := allocs + 1
    for (f,i) in p.fns.zipIdx do
      if f.body.isSome then bodies := bodies + 1
      if let some (.Host _) := f.intrinsic then
        let bad := {p with fns := p.fns.set i {f with body := some []}}
        if NoHostBodies bad then failCheck s!"host body accepted at {path}/{i}"
        hosts := hosts + 1
  IO.println s!"declarations {paths.length} {bodies} {hosts} {allocs}"
