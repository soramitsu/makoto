import DataErasedReceipts

/-! Replay real release files against four decoded ghost programs.
    Corrupt the arithmetic witness separately from its identity. -/
open Makoto.S1 Schema Raw Full Goal Erased.Interleaved NativeProof
open Table.Receipts
set_option autoImplicit false
set_option maxRecDepth 65536

private def failed {α : Type} (s : String) : IO α := throw (IO.userError s)

private def check (path : String) (functions total : Nat) : IO Unit := do
  let dir := System.FilePath.mk path
  let read := fun file => do return (← IO.FS.readBinFile (dir / file)).data.toList
  let core ← read "core.json"
  let base ← read "base"
  let mut proof : List (List File) := []
  for (line,i) in (← IO.FS.lines (dir / "counts")).toList.zipIdx do
    let some count := line.toNat? | failed "count"
    let mut row := []
    for j in [:count] do
      row := row ++ [⟨← read s!"{i}.{j}.goal",← read s!"{i}.{j}.cert"⟩]
    proof := proof ++ [row]
  let some (p,rows) := verify core base id 64 proof | failed "receipt replay"
  unless p.fns.length == functions && proof.flatten.length == total do failed "coverage"
  let some (first::second::rest) := proof[5]? | failed "function"
  let some (_,g::_) := rows[5]? | failed "goal"
  let some c := EvidenceRead.read first.bytes | failed "receipt"
  let zero := {c with weights := c.weights.map (·.map fun _ => 0)}
  let damaged := {first with bytes := EvidenceWire.render zero}
  unless binds base c.id damaged && !Package.files.check damaged.bytes g do failed "zero weights"
  let replace := fun (x : File) => proof.set 5 (x::second::rest)
  let altered := fun (e : EvidenceReplay.Cert) => replace {first with bytes := EvidenceWire.render e}
  for bad in [proof.dropLast,proof ++ [[]],proof.set 5 (second::rest),
      proof.set 5 (first::first::second::rest),proof.set 5 (second::first::rest),
      replace damaged,replace {first with bytes := first.bytes ++ [0]},
      replace {first with goal := first.goal.reverse},
      altered {c with id := c.id ++ "0"},altered {c with base := c.base.reverse},
      altered {c with goal := c.goal.reverse},altered {c with profile := "makoto-linear/3"}] do
    if (verify core base id 64 bad).isSome then failed "accepted edited file table"
  if (verify (core ++ [0]) base id 64 proof).isSome then failed "changed program"
  if (verify core base.reverse id 64 proof).isSome then failed "changed base"

def main (args : List String) : IO Unit := do
  let [a,b,c,d] := args | failed "expected four release tables"
  check a 8 10
  check b 7 4
  check c 8 11
  check d 8 11
  IO.println "36 native receipts verified in four programs, 48 table edits and 8 input edits rejected"
