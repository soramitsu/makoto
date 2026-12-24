import CounterGoalPacket

open Makoto.S1 CoreVC.Native NativeProof CoreJson Counter

private def octets (path : System.FilePath) : IO (List UInt8) := do
  return (← IO.FS.readBinFile path).data.toList

private def coefficient : J → Option Int
  | .str txt => txt.toInt?
  | _ => none

private def values {α : Type} (f : J → Option α) : J → Option (List α)
  | .arr xs => xs.mapM f
  | _ => none

private def matrix : J → Option Goals.Matrix
  | .arr [.nat width,branches] => return ⟨width,← values (values (values coefficient)) branches⟩
  | _ => none

private def one (prelude : List UInt8) (out root : System.FilePath) : IO Unit := do
  let core ← octets (root/"core.json")
  let manifest ← octets (root/"arith.ofuda")
  let keys := (← (root/"arith.evidence").readDir).toList.map (·.fileName)
  let fs ← keys.mergeSort.mapM fun (name : String) => do
    return (name,← octets (root/"arith.evidence"/name))
  let pkg : Published.Package := ⟨core,manifest,fs⟩
  let docDir := out/root.fileName.get!
  let some rows := Verify.parse 256 (← octets (docDir/"matrices.json")) |
    throw (IO.userError "matrix rows")
  let some ms := values matrix rows | throw (IO.userError "matrix encoding")
  let run := Goals.check 64 prelude
  unless run pkg ms && run {pkg with files := fs.reverse} ms do
    throw (IO.userError "regenerated replay")
  let bad := ms.map fun m => {m with signed := m.signed.map (·.map (·.map fun _ => 0))}
  if run pkg ms.tail || run pkg ms.reverse || run pkg bad || run pkg (ms ++ ms) ||
    run {pkg with files := fs.tail} ms || run {pkg with ofuda := manifest.drop 1} ms ||
    Goals.check 64 (prelude ++ [0]) pkg ms || Goals.check 0 prelude pkg ms then
    throw (IO.userError "accepted altered package")
  let mutations ← (docDir/"mutations").readDir
  for file in mutations do
    let raw ← octets file.path
    if (Goals.read 64 raw).isSome then throw (IO.userError s!"accepted edit {file.fileName}")
  let renamed ← octets (docDir/"renamed.json")
  let some before := Goals.read 64 core | throw (IO.userError "read")
  let some after := Goals.read 64 renamed | throw (IO.userError "unexpected rejection of rename")
  let mut changed := 0
  unless before.length == after.length do throw (IO.userError "rename changed count")
  for g in before, h in after do
    unless g.name == h.name && g.statement.replace "x0_n" "x0_seed" == h.statement do
      throw (IO.userError "wrong effect of renaming")
    if g.statement != h.statement then changed := changed+1
  if changed == 0 || run {pkg with core := renamed} ms ||
    Packet.check 64 prelude pkg (Goals.inputs after ms) then
    throw (IO.userError "missed stale goal identity")
  IO.println s!"{root.fileName.get!} {ms.length} receipts, {mutations.size} Core edits, {changed} renamed goals, 8 package edits"

def main (args : List String) : IO Unit := do
  let file::out::roots := args | throw (IO.userError "prelude output packages ...")
  let prelude ← octets file
  for root in roots do one prelude out root
