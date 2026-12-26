import DataExampleFiles

/-! A computed observation of ExampleGoals.Scalar.filesCorrect. -/
open Makoto.S1.Raw.Full.Goal NativeProof

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the directory of the file table")
  let dir := System.FilePath.mk path
  let read := fun file => do return (← IO.FS.readBinFile (dir / file)).data.toList
  let core ← read "core.json"
  let mut rows : List (List Cert.Bytes) := []
  for (line,i) in (← IO.FS.lines (dir / "counts")).toList.zipIdx do
    let some count := line.toNat? | throw (IO.userError "invalid count")
    let mut row := []
    for j in [:count] do
      row := row ++ [← read s!"{i}.{j}.cert"]
    rows := rows ++ [row]
  let some p := ExampleGoals.Scalar.verifyFiles core rows | throw (IO.userError "refused package")
  let some qs := p.examples.mapM (ExampleGoals.questions p) | throw (IO.userError "missing example")
  for e in p.examples do
    if ExampleGoals.Scalar.check p {e with positive := !e.positive} then
      throw (IO.userError "accepted reversed example")
  -- Keep the row count unchanged while damaging the first nonempty row.
  let some i := rows.findIdx? (fun row => !row.isEmpty) | throw (IO.userError "expected a nonempty row")
  let some (first :: rest) := rows[i]? | throw (IO.userError "missing receipt")
  for bad in [rest, first :: first :: rest, (first ++ [0]) :: rest] do
    if (ExampleGoals.Scalar.verifyFiles core (rows.set i bad)).isSome then
      throw (IO.userError "accepted a changed row")
  if (ExampleGoals.Scalar.verifyFiles (core ++ [0]) rows).isSome then
    throw (IO.userError "accepted noncanonical Core")
  IO.println s!"{p.package} {p.fns.length} {rows.flatten.length} {qs.flatten.length} {4 + p.examples.length}"
