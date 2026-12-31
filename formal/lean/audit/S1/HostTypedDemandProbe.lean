import HostTypedDemandPackage

/-! Recheck all decoded definitions and the checked applications in
    executable clauses. Mutations retain the surrounding program. -/
open Makoto.S1 Raw.Full Raw.Full.Goal
open WindowsMeaning.Specifications.Demands
set_option autoImplicit false
set_option maxRecDepth 65536

private def fail {α : Type} (why : String) : IO α :=
  throw (IO.userError ("definition demands " ++ why))

private def casesOf : List String :=
  ["codec","crypto","divrem","echo","files","fill","gate","ledger","mask","octet",
    "pair","search","tls","transfer","workspace"]

private def edit (p : Schema.Program) (i : Nat) (g : Schema.SpecFn) : IO Unit := do
  if table {p with specFns := p.specFns.set i g} then fail ("unsupported definition " ++ p.package)

private def controls (p : Schema.Program) (r : WindowsMeaning.Table) : IO Unit := do
  let name := p.package
  if name == "codec" then
    let some g := p.specFns[0]? | fail "encode"
    let .SeqPush first last := g.body.kind | fail "push"
    let .Binary .Div a b := last.kind | fail "division"
    for text in ["0","invalid"] do
      let changed := {last with kind := .Binary .Div a {b with kind := .Int text}}
      edit p 0 {g with body := {g.body with kind := .SeqPush first changed}}
  if name == "divrem" then
    for i in [2,3] do
      let some g := p.specFns[i]? | fail "division"
      edit p i {g with requires := []}
    for i in [9,10] do
      let some f := p.fns[i]? | fail "selection"
      let [c] := f.ensures | fail "post"
      let .Match a [⟨pat,yes⟩,other] := c.prop.kind | fail "Some"
      let .Binary .And _ rhs := yes.kind | fail "legal"
      let changed := {c.prop with kind := .Match a [⟨pat,rhs⟩,other]}
      if approved p r f changed then fail "missing nonzero test"
  if name == "search" then
    let some g := p.specFns[0]? | fail "order"
    let .Forall [a,b] prop := g.body.kind | fail "ranges"
    edit p 0 {g with body := {g.body with kind := .Forall [b,a] prop}}
  if name == "echo" || name == "ledger" then
    let some g := p.specFns[0]? | fail "recursion"
    let .If _ _ step := g.body.kind | fail "recursive guard"
    edit p 0 {g with body := step}
  if name == "workspace" then
    let some g := p.specFns[1]? | fail "visit"
    edit p 1 {g with requires := []}
    let .If _ base step := g.body.kind | fail "zero case"
    edit p 1 {g with body := {g.body with kind := .If base base step}}

def main (args : List String) : IO Unit := do
  let [inputs] := args | fail "inputs"
  let mut count := 0
  let mut defs := 0
  let mut calls := 0
  for name in casesOf do
    let bs := (← IO.FS.readBinFile (System.FilePath.mk inputs / (name ++ ".json"))).data.toList
    let ids := if name == "echo" then [10] else []
    let some (p,r) := WindowsMeaning.Specifications.Demands.check bs ids | fail name
    unless p.package == name do fail "package"
    defs := defs + p.specFns.length
    for f in p.fns do
      if f.body.isSome then
        count := count + 1
        for c in f.requires ++ f.ensures do
          let some labels := sites c.prop | fail "clause"
          calls := calls + labels.length
    controls p r
    IO.println s!"{name} checked definition demands"
    (← IO.getStdout).flush
  unless count == 74 && defs == 16 && calls == 18 do fail s!"coverage {count} {defs} {calls}"
  IO.println "Checked 16 definitions and 18 contract calls across 74 bodies. Rejected 11 invalid edits."
