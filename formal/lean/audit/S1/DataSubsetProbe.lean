import DataSubsetCert

/-! Candidate selection is untrusted. Drop unsupported bodies until the
    remaining declarations pass unchanged, and recheck the set as a unit. -/
open Makoto.S1 Schema Raw Full Goal
set_option autoImplicit false
set_option maxRecDepth 8192

private def issue {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def checkScalar (bytes : List UInt8) (p : Program) (slots : List Nat) : IO Nat := do
  unless Subset.verify bytes slots (fun _ => Subset.Scalar.accepts) do issue "invalid scalar selection"
  if Subset.passes p [] Subset.Scalar.accepts ||
      Subset.passes p (p.fns.length :: slots) Subset.Scalar.accepts ||
      Subset.passes p slots (fun _ => false) then issue "incomplete selection"
  let mut tested := 0
  for i in slots do
    let some f := p.fns[i]? | issue "missing function"
    let some gs := goals p f | issue "refused body"
    for g in gs do
      let edits := [{g with claim := .prop false},{g with hyps := .prop true :: g.hyps},
        {g with cls := .termination},{g with site := none},
        {g with binders := ⟨97,.Bool,.result⟩ :: g.binders}]
      if edits.any Subset.Scalar.accepts then issue "accepted changed row"
      tested := tested + edits.length
  return tested

private def shrink (p : Program) : Nat → List Nat → List Nat
  | 0, ids => ids
  | k+1, ids =>
    let q := Subset.program p ids.contains
    let rest := ids.filter fun i => q.fns[i]?.any fun f =>
      Calls.function handed q f && equalRows p q f
    if rest == ids then ids else shrink p k rest

private def observe (path : String) : IO Unit := do
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some p := Subset.readCore bytes | issue "Core"
  let ids := p.fns.zipIdx.filterMap fun (f,i) => if f.body.isSome then some i else none
  let kept := shrink p ids.length ids
  unless Subset.check p kept.contains do issue s!"refused selection in {p.package}"
  let mut count := 0
  let mut laws := 0
  let mut finite := 0
  for i in kept do
    let some f := p.fns[i]? | issue "slot"
    let some gs := goals p f | issue "missing obligations"
    count := count + gs.length
    laws := laws + (gs.filter (·.cls == .lemmaLaw)).length
    if !f.mayDiverge then finite := finite+1
  let rejected := ids.filter fun j => !kept.contains j
  for j in rejected do
    if Subset.check p (j::kept).contains then issue "unnecessary omission"
  let changes ← if ["gate","files","tls"].contains p.package then
    checkScalar bytes p kept else pure 0
  let figures := [kept.length,ids.length,count,laws,finite,rejected.length,changes]
  let model := if Laws.modeled p id then 1 else 0
  let values := (figures ++ [model] ++ kept).map toString
  IO.println (String.intercalate " " (p.package :: values))

def main (args : List String) : IO Unit := do
  for path in args do observe path
