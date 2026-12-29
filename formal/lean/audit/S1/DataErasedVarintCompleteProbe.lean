import DataErasedVarintComplete
import ErasedPrinter
open Makoto.S1 Schema Raw Full Goal Erased.Interleaved Erased.Varint
set_option autoImplicit false
set_option maxRecDepth 8192

namespace CalleeTest

private def failed {α : Type} (s : String) : IO α := throw (IO.userError s)

/-- Change the selected operand in the decoded statement. The test cases
    include the loop body and a branch in the loop condition. -/
private def change (site : Nat) (value : String) : Nat → Stmt → Stmt
  | 0,t => t
  | d+1,t =>
    let below := change site value d
    match t.kind with
    | .While head c inv dec body u =>
      {t with kind := .While (head.map below) c inv dec (body.map below) u}
    | .If c a b => {t with kind := .If c (a.map below) (b.map below)}
    | .Let j (.Binary op a (.Const (.Int _ ty))) =>
      if t.site == site then {t with kind := .Let j (.Binary op a (.Const (.Int value ty)))} else t
    | _ => t

private def altered (p : Program) (i site : Nat) (value : String) (v : UInt64) : IO Unit := do
  let some f := p.fns[i]? | failed "function"
  let some b := f.body | failed "body"
  let f := {f with body := some (b.map (change site value 4))}
  let p := {p with fns := p.fns.set i f}
  let some rows := Table.inspect Calls.sure (Table.retain p keep) level 64 | failed "altered layout"
  unless caller rows && !complete rows do failed s!"unexpected edit verdict at {i}"
  let some gs := rows.lookup i | failed "missing callee"
  if gs.all (proves i) then failed s!"accepted changed body {i}"
  let .success out := Calls.enter p 47 (arguments 1 v) ⟨900,3⟩ 1500 | failed s!"execution {i}"
  unless out.value == bit false do failed s!"expected false {i}"

def test (bs : List UInt8) : IO Unit := do
  let some (p,_,_,rows) := Erased.Varint.verify bs 64 | failed "complete verification"
  for (i,site,value,v) in [(7,16,"127",255),(8,9,"0",0),(23,2,"7",128),
      (30,11,"129",128),(31,21,"127",128)] do
    altered p i site value v
  let mut missing := 0
  for (i,body,laws) in [(7,54,5),(8,31,0),(23,12,1),(30,14,0),(31,31,1)] do
    let some f := p.fns[i]? | failed "function"
    let some gs := rows.lookup i | failed "callees"
    let some original := Erased.goals p f 64 | failed s!"original {i}"
    let raw := gs.filter (fun g => decide (g.cls ≠ .lemmaLaw))
    unless raw.length == body && gs.length == body+laws &&
        erasedRows p f gs == erasedRows p f original do failed s!"row counts or order {i}"
    for g in gs do
      if proves i {g with claim := .prop false} then failed s!"false claim {i}"
      if !proves i {g with hyps := []} then missing := missing + 1
    IO.println s!"function {i}"
    for row in erasedRows p f raw do IO.println row
  unless missing == 137 do failed s!"missing contexts {missing}"

end CalleeTest

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected prost Core")
  CalleeTest.test (← IO.FS.readBinFile path).data.toList
  IO.println ("149 callee goals proved, 177 total, 149 false claims, 137 missing contexts " ++
    "and 5 changed callees rejected with 5 changed returns")
