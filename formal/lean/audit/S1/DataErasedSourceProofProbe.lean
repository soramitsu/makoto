import DataErasedSourceProof

/-! Native certificate rows cover the lemma declarations and ordinary
    goals. Additional instantiated conclusions need independent proofs. -/
open Makoto.S1 Schema Raw Full Goal Erased.Interleaved
open Table.Receipts
set_option autoImplicit false
set_option maxRecDepth 65536

private def failed {α : Type} (s : String) : IO α := throw (IO.userError s)

private def check (path : String) (functions total uses : Nat) : IO Unit := do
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
  let fns := proof.take functions
  let [decl] := proof.drop functions | failed "one lemma expected"
  let [first,last] := decl | failed "declaration"
  let as := fun lemmas ordinary => Table.SourceProof.Proofs.mk base lemmas ordinary
  let run := fun info => Table.SourceProof.verify core id id 64 info
  let some (p,rows) := run (as [decl] fns) | failed "replay"
  let calls := rows.flatMap fun item => item.2.filter (·.cls == .lemmaLaw)
  unless calls.length == uses && proof.flatten.length == total do failed "counts"
  for g in calls do
    if Table.SourceProof.derived p [(0,[{g with claim := .prop false}])] then
      failed "unproved instantiated law"
  let bad := {last with bytes := last.bytes ++ [0]}
  for changed in [as [] fns,as [decl,decl] fns,as [[first]] fns,as [[last,first]] fns,
      as [[first,bad]] fns,as [decl] (fns ++ [decl]),as [decl] (fns.set 5 decl)] do
    if (run changed).isSome then failed "changed row"
  if (Table.Receipts.verify core base id 64 fns).isSome then failed "no proof for call laws"

def main (args : List String) : IO Unit := do
  let [a,b] := args | failed "expected two release tables"
  check a 7 9 2
  check b 9 14 3
  IO.println "23 native receipts and 5 instantiated laws checked, 5 false laws and 16 incomplete or changed tables rejected"
