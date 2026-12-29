import DataErasedEvidence

/-! A small proof route with explicit site, class and proof choice.
    Exercise the full package verifier on two compiled programs. -/
open Makoto.S1 Schema Raw Full Goal Erased.Interleaved
set_option autoImplicit false
set_option maxRecDepth 8192

private structure Step where
  site : Nat
  cls : Class
  equal : Bool

private def accepts (s : Step) (g : Obligation) : Bool :=
  decide (g.site = some s.site ∧ g.cls = s.cls) &&
    (if s.equal then Table.decideGoal g else Erased.Universal.admits g)

private def route : Package.Replay Step where
  check := accepts
  sound := by
    intro _ p a g ok
    have hit := ((Bool.and_eq_true _ _).mp ok).2
    split at hit
    · exact Table.decided hit
    · exact Erased.Universal.valid hit

private def exchange : List Step :=
  [⟨1,.assertion,true⟩,⟨2,.assertion,true⟩,⟨4,.postcondition,true⟩,⟨4,.postcondition,true⟩]

private def relay : List Step :=
  [⟨0,.precondition,true⟩,⟨2,.assertion,true⟩,⟨3,.assertion,true⟩,
    ⟨4,.postcondition,true⟩,⟨4,.postcondition,true⟩]

private def retry : List Step :=
  [⟨1,.assertion,false⟩,⟨2,.assertion,false⟩,⟨4,.postcondition,true⟩,⟨7,.postcondition,true⟩]

private def failed {α : Type} (s : String) : IO α := throw (IO.userError s)

private def check (path : String) (rows : List (List Step)) : IO Unit := do
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some (p,_) := Table.verifyEntries bytes (fun _ => true) id 64 | failed "whole program"
  let verify := fun bs => Table.Evidence.verify route bs id 64
  let some q := verify bytes rows | failed "evidence"
  unless p.fns.length == rows.length && q.fns.length == rows.length do failed "functions"
  let some (s::ss) := rows[5]? | failed "missing goal"
  for wrong in [rows.dropLast,rows ++ [[]],rows.set 0 [s],rows.set 5 ss,
      rows.set 5 (s::s::ss),rows.set 5 (ss ++ [s]),rows.set 5 (rows[6]?.getD []),
      rows.set 5 ({s with site := 9}::ss),rows.set 5 ({s with cls := .postcondition}::ss)] do
    if (verify bytes wrong).isSome then failed "evidence edit"
  for wrong in [bytes.dropLast,bytes ++ [0]] do
    if (verify wrong rows).isSome then failed "noncanonical bytes"

def main (args : List String) : IO Unit := do
  let [a,b] := args | failed "expected two compiled programs"
  let empty := List.replicate 5 []
  check a (empty ++ [exchange,relay,[⟨1,.precondition,true⟩]])
  let rows := empty ++ [retry,[]]
  check b rows
  let bytes := (← IO.FS.readBinFile b).data.toList
  let changed := retry.set 0 ⟨1,.assertion,true⟩
  if (Table.Evidence.verify route bytes id 64 (rows.set 5 changed)).isSome then
    failed "wrong proof route"
  IO.println "2 whole programs, 15 function rows and 14 goals verified, 19 evidence edits and 4 byte edits rejected"
