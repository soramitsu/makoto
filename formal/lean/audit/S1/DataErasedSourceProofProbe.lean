import DataErasedTransfer

/-! Verify both proof routes for two original declarations. Two
    additional uses require the declaration evidence and supply
    reversed arguments or checked integer expressions. -/
open Makoto.S1 Schema Raw Full Goal Erased.Interleaved
open Table.Receipts
set_option autoImplicit false
set_option maxRecDepth 65536

private def failed {α : Type} (s : String) : IO α := throw (IO.userError s)

private def check (path : String) (functions total uses : Nat) (alternate : Option Table.Transfer.Arguments) : IO Unit := do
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
  let rename : Table.Transfer.Hint := fun _ _ _ => alternate.getD Table.Transfer.Actual.slot
  let run := fun info => Table.Transfer.verify core id id 64 info rename
  let direct := fun info => Table.SourceProof.verify core id id 64 info
  unless (direct (as [decl] fns)).isSome == alternate.isNone do failed "independent route"
  let some (p,rows) := run (as [decl] fns) | failed "replay"
  let calls := rows.flatMap fun item => item.2.filter (·.cls == .lemmaLaw)
  unless calls.length == uses && proof.flatten.length == total do failed "counts"
  let some ds := LemmaQuestions.goals p 0 | failed "declaration obligations"
  for (i,gs) in rows do
    for (g,j) in gs.zipIdx do
      if g.cls == .lemmaLaw then
        let wrong := {g with claim := .prop false}
        for change in [wrong,{g with claim := .not g.claim},{g with hyps := []}] do
          if Table.Transfer.discharged p rename [(i,gs.set j change)] then
            failed "unsupported instantiated law"
        let skeleton := (ds.filter Table.Transfer.conclusion).map (Table.Transfer.onRow (rename i g.site 0))
        if Table.Transfer.enables g gs skeleton then failed "missing declaration body"
        if Table.SourceProof.derived p [(i,[wrong])] then failed "unproved instantiated law"
  let wrong : Table.Transfer.Hint := fun _ _ _ i => .slot (if alternate.isSome then i else i + 1000)
  if Table.Transfer.discharged p wrong rows then failed "changed variable map"
  if (Table.Transfer.verify core id id 64 (as [decl] fns) wrong).isSome then
    failed "unchecked argument"
  let bad := {last with bytes := last.bytes ++ [0]}
  for changed in [as [] fns,as [decl,decl] fns,as [[first]] fns,as [[last,first]] fns,
      as [[first,bad]] fns,as [decl] (fns ++ [decl]),as [decl] (fns.set 5 decl)] do
    if (run changed).isSome then failed "changed row"
    if alternate.isNone && (direct changed).isSome then failed "changed evidence"
  if (Table.Receipts.verify core base id 64 fns).isSome then failed "no proof for call laws"

def main (args : List String) : IO Unit := do
  let [a,b,c,d] := args | failed "expected four release tables"
  check a 7 9 2 none
  check b 9 14 3 none
  check c 7 6 1 (some (fun i => .slot (if i == 0 then 1 else 0)))
  let some first := Table.Transfer.actual (.bin .add (.var (.free 1 (.Int .U32))) (.int 1))
    | failed "increment"
  let some second := Table.Transfer.actual (.bin .sub (.var (.free 0 (.Int .U32))) (.int 1))
    | failed "decrement"
  check d 7 6 1 (some (fun i => if i == 0 then first else second))
  IO.println ("35 native receipts and 7 instantiated laws checked, " ++
    "28 invalid derivations, 4 wrong maps and 32 incomplete or changed tables rejected")
