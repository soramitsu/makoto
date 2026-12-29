import HostCryptoCover
import HostReadyInputs

/-! Reject edited body tables and signatures. Also replace a clause by a
    specification call at the root and inside two otherwise supported forms. -/
open Makoto.S1 Schema HostLive HostLive.Samples StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192

private def reject (p : Schema.Program) (i : Nat) (f : Func) : IO Unit := do
  if CryptoCover.verify {p with fns := p.fns.set i f} then
    failCase s!"accepted changed declaration at {i}"

private def calls (c : Clause) : List Clause :=
  let invoke := {c.prop with kind := .Call 0 []}
  [{c with prop := invoke},
   {c with prop := {c.prop with kind := .Old invoke}},
   {c with prop := {c.prop with kind := .Binary .And c.prop invoke}}]

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected Crypto"
  let p ← Samples.program path
  unless CryptoCover.verify p do failCase "Crypto body table"
  let some (g : Func) := p.fns[7]? | failCase "missing wrapper"
  let [pre] := g.requires | failCase "wrapper condition"
  let edits := [{p with entry := none}, {p with entry := some 6}, {p with fns := p.fns ++ [g]}]
  if edits.any CryptoCover.verify then failCase "accepted wrong entry or extra body"
  let mut tables := edits.length
  let mut clauses := 0
  for i in [5,6,7,8] do
    let some (f : Func) := p.fns[i]? | failCase "missing function"
    let changed := [
      {f with body := none},
      {f with name := {f.name with name := "renamed"}},
      {f with mayDiverge := true},
      {f with intrinsic := some (.Heap .VecTryReserve)},
      {f with ret := .Bool},
      {f with params := [⟨0,.Value⟩]},
      {f with requires := pre::f.requires},
      {f with ensures := pre::f.ensures}]
    for alt in changed do reject p i alt
    tables := tables + changed.length
    for (c,j) in f.requires.zipIdx do
      for alt in calls c do
        reject p i {f with requires := f.requires.set j alt}
        clauses := clauses + 1
    for (c,j) in f.ensures.zipIdx do
      for alt in calls c do
        reject p i {f with ensures := f.ensures.set j alt}
        clauses := clauses + 1
  reject p 7 {g with params := g.params.set 3 ⟨3,.Ref⟩}
  reject p 7 {g with params := g.params.set 0 ⟨1,.Ref⟩}
  tables := tables + 2
  for j in [:4] do
    let some (d : LocalDecl) := g.locals[j]? | failCase "missing parameter"
    reject p 7 {g with locals := g.locals.set j {d with ty := .Slice (.Int .U16)}}
    tables := tables + 1
  IO.println s!"Crypto body table checked, {tables} table edits and {clauses} spec call edits rejected"
