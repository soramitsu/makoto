import CounterMatrixPacket

open NativeProof Makoto.S1 CoreVC.Native CoreJson Counter

private def octets (path : System.FilePath) : IO (List UInt8) := do
  return (← IO.FS.readBinFile path).data.toList

private def number : J → Option Int
  | .str s => s.toInt?
  | _ => none

private def arr {α : Type} (f : J → Option α) : J → Option (List α)
  | .arr xs => xs.mapM f
  | _ => none

private def same (g : Goals.Goal) (m : Goals.Matrix) (r : J) : Option Bool := do
  let .arr [.str name,.str cls,.str selector,.nat width,branches] := r | none
  let route ← match g.selector with
    | .direct => some "direct"
    | .bounds => some "bounds"
    | .congruence => some "congruence"
    | _ => none
  let rows ← arr (arr (arr number)) branches
  return g.name == name && cls == g.kind && route == selector && m.width == width && rows == m.signed

private def run (prelude : List UInt8) (out root : System.FilePath) : IO Unit := do
  let core ← octets (root / "core.json")
  let ofuda ← octets (root / "arith.ofuda")
  let keys := (← (root / "arith.evidence").readDir).toList.map (·.fileName)
  let fs ← keys.mergeSort.mapM fun (name : String) => do
    return (name,← octets (root / "arith.evidence" / name))
  let pkg : Published.Package := ⟨core,ofuda,fs⟩
  let check := Matrices.Packet.check 64 prelude
  unless check pkg do throw (IO.userError "Core-only generation and receipt replay")
  if check {pkg with files := fs.tail} || check {pkg with core := core.drop 1} ||
      check {pkg with ofuda := ofuda.drop 1} || Matrices.Packet.check 0 prelude pkg ||
      Matrices.Packet.check 64 (prelude ++ [0]) pkg then
    throw (IO.userError "accepted altered package")
  -- Read the comparison data only after replay of the actual package.
  let key := root.fileName.get!
  let some (.arr rows) := Verify.parse 256 (← octets (out / key / "rows.json")) |
    throw (IO.userError "matrix data")
  let some gs := Goals.read 64 core | throw (IO.userError "goal generation")
  unless gs.length == rows.length do throw (IO.userError "matrix count")
  let mut n := 0
  for (g,i) in gs.zipIdx, r in rows do
    let some m := Matrices.Packet.generate g | throw (IO.userError s!"matrix failure {key} {i}")
    unless same g m r == some true do throw (IO.userError s!"matrix mismatch {key} {i}")
    n := n + m.signed.length
  IO.println s!"{key} Core generated {gs.length} goals and {n} branches, checked 5 package edits"

def main (args : List String) : IO Unit := do
  let file::out::roots := args | throw (IO.userError "prelude output packages ...")
  let prelude ← octets file
  for root in roots do run prelude out root
