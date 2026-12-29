import DataErasedDemand
import ErasedPrinter

/-! Proof trees nested under executable branches, including a direct
    call in one arm, nested conditionals and a three-arm switch. -/
open Makoto.S1 Schema Raw Full Goal Erased.Interleaved
set_option autoImplicit false
set_option maxRecDepth 8192

private def failed {α : Type} (s : String) : IO α := throw (IO.userError s)

private def observed (s : Calls.State) :=
  (s.live.fid,s.live.store.locals,s.live.store.retired,s.saved.map (·.fid),s.room)

private def execution (p : Schema.Program) (x : Int) (multi : Bool) : IO Unit := do
  let args := [number x .U32]
  let q := Table.table p
  let depth := if x == 0 then 2 else 1
  let steps := if multi then (if x == 0 then 7 else 3) else (if x == 0 then 8 else 6)
  let work := if multi then steps else (if x == 1 then 6 else 8)
  let b : Budget := ⟨steps,depth⟩
  let .success a := Calls.enter p 6 args b work | failed "original branch"
  let .success r := Calls.enter q 6 args b work | failed "projected branch"
  unless a.value == number x .U32 && r.value == a.value && a.state.ticks == steps &&
      r.state.ticks == steps && a.history.length == work &&
      a.history.map observed == r.history.map observed &&
      (a.history.map (·.saved.length)).max?.getD 0 + 1 == depth do failed "branch observations"
  for (budget,n) in [(⟨steps-1,depth⟩,work),(b,work-1),(⟨steps,depth-1⟩,work)] do
    let .rejected .limit i j := Calls.enter p 6 args budget n | failed "limit"
    let .rejected .limit k l := Calls.enter q 6 args budget n | failed "projection limit"
    unless i == k && j == l do failed "changed limit"

private def changes (p : Schema.Program) (f : Func) : IO Unit := do
  let some [init,x,tail] := f.body | failed "entry"
  let .If c [a,call,store,exit] [y,branch,b] := x.kind | failed "outer condition"
  let .If d [u,v] [] := branch.kind | failed "inner condition"
  let .Call dst _ args ghosts := call.kind | failed "nested call"
  let .Ghost (.AssertBy ax [s]) := a.kind | failed "local proof"
  let .Ghost (.AssertBy bx [t]) := b.kind | failed "later proof"
  let .Ghost (.AssertBy ux [w]) := u.kind | failed "innermost proof"
  let bad := fun (step : Stmt) (g : Spec) (body : GhostStmt) =>
    {step with kind := .Ghost (.AssertBy {g with kind := .Bool false} [body])}
  let make := fun (first use last inner : Stmt) =>
    let z := {branch with kind := .If d [inner,v] []}
    let root := {x with kind := .If c [first,use,store,exit] [y,z,last]}
    {p with fns := p.fns.set 6 {f with body := some [init,root,tail]}}
  let recCall := {call with kind := .Call dst (.Fn 6) args ghosts}
  let wrong := {call with kind := .Call dst (.Fn 5) [.Value (.Const (.Int "5" .U32))] ghosts}
  let assumed := {u with kind := .Ghost (.AssertBy ux [{w with kind := .Assume ux}])}
  for altered in [make (bad a ax s) call b u,make a call (bad b bx t) u,
      make a call b (bad u ux w),make a call b assumed,make a recCall b u,
      make a wrong b u,make u call b a,make a call u b] do
    let some (n,bits) := Windows.CoreBytes.encode 512 (Schema.encode altered) | failed "encoding"
    let bytes := (List.range n).map fun i => (bits >>> (8*i)).toUInt8
    unless (Erased.read bytes).isSome do failed "decoded branch"
    if (Table.verifyEntries bytes (fun _ => true) id 64).isSome then failed "changed branch"

private def encoded (p : Schema.Program) : IO (List UInt8) := do
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failed "encoding"
  return (List.range n).map fun i => (w >>> (8*i)).toUInt8

private def assumptions (make : (Nat → Stmt → Stmt) → Schema.Program) : IO Unit := do
  let edit := fun (mask : Nat) (inside wrong : Bool) (i : Nat) (x : Stmt) => Id.run do
    if !mask.testBit i then return x
    let .Ghost (.AssertBy ax [s]) := x.kind | return x
    let .Assert localClaim _ := s.kind | return x
    let replace := fun (g : Spec) => if wrong then {g with kind := .Bool false} else g
    let k := if inside then GhostKind.AssertBy ax [{s with kind := .Assume (replace localClaim)}]
      else GhostKind.Assume (replace ax)
    return {x with kind := .Ghost k}
  for inside in [true,false] do
    for mask in [1:8] do
      let q := make (edit mask inside false)
      let bs ← encoded q
      if (Table.verifyAll bs id 64).isSome then failed "unproved assumption"
      let some (original,rows) := Table.Demand.verify bs id 64 | failed "branch assumption"
      unless (← encoded original) == bs do failed "changed branch"
      let count := if inside then 0 else ((List.range 3).filter mask.testBit).length
      let some (_,gs) := rows[6]? | failed "missing row"
      unless gs.length + count == 9 do failed "missing guard obligation"
      let bad ← encoded (make (edit mask inside true))
      let some (_,extra) := Table.Demand.inspectAt bad id 64 | failed "false claim omitted"
      if Erased.Universal.complete extra || (Table.Demand.verify bad id 64).isSome then
        failed "proved false assumption"

private def branchProof (p : Schema.Program) (f : Func) : IO Unit := do
  let some [init,x,tail] := f.body | failed "entry"
  let .If c [a,call,store,exit] [y,branch,b] := x.kind | failed "outer condition"
  let .If d [u,v] [] := branch.kind | failed "inner condition"
  let make := fun (change : Nat → Stmt → Stmt) =>
    let z := {branch with kind := .If d [change 1 u,v] []}
    let root := {x with kind := .If c [change 0 a,call,store,exit] [y,z,change 2 b]}
    {p with fns := p.fns.set 6 {f with body := some [init,root,tail]}}
  assumptions make

private def switchProof (p : Schema.Program) (f : Func) : IO Unit := do
  let some [x] := f.body | failed "switch body"
  let .Switch test [zero,one,other] := x.kind | failed "switch"
  let [a,call,write,out] := zero.body | failed "zero arm"
  let [b,exit] := one.body | failed "one arm"
  let [c,done] := other.body | failed "default arm"
  let .Call dst _ args ghosts := call.kind | failed "call"
  let .Ghost (.AssertBy claim [inner]) := c.kind | failed "default proof"
  let make := fun (arms : List SwitchArm) =>
    let root := {x with kind := .Switch test arms}
    {p with fns := p.fns.set 6 {f with body := some [root]}}
  let revise := fun (change : Nat → Stmt → Stmt) =>
    make [{zero with body := [change 0 a,call,write,out]},
          {one with body := [change 1 b,exit]},{other with body := [change 2 c,done]}]
  assumptions revise
  let recCall := {call with kind := .Call dst (.Fn 6) args ghosts}
  let wrong := {call with kind := .Call dst (.Fn 5) [.Value (.Const (.Int "5" .U32))] ghosts}
  let use := fun (y : Stmt) => {zero with body := [a,y,write,out]}
  let bad := {c with kind := .Ghost (.AssertBy {claim with kind := .Bool false} [inner])}
  for arms in [[zero,zero,other],[other,zero,one],
      [zero,{one with body := [a,exit]},other],[{zero with body := [b,call,write,out]},one,other],
      [zero,one,{other with body := [bad,done]}],[zero,one,{other with body := [b,done]}],
      [use recCall,one,other],[use wrong,one,other]] do
    let bytes ← encoded (make arms)
    unless (Erased.read bytes).isSome do failed "decoded switch"
    if (Table.verifyEntries bytes (fun _ => true) id 64).isSome then failed "changed switch"

private def check (a : String) (multi : Bool) : IO Unit := do
  let bytes := (← IO.FS.readBinFile a).data.toList
  let some (p,rows) := Table.verifyAll bytes id 64 | failed "whole program"
  let some f := p.fns[6]? | failed "checked"
  unless (Goal.goals p f).isNone do failed "ordinary generator changed"
  let mut stripped := 0
  for (i,count) in [(5,2),(6,9)] do
    let some g := p.fns[i]? | failed "body"
    let some (_,gs) := rows[i]? | failed "row"
    unless gs.length == count do failed "branch count"
    IO.println s!"function {i}"
    for line in erasedRows p g gs do IO.println line
    for question in gs do
      if Erased.Universal.admits {question with claim := .prop false} then failed "false claim"
      if !Erased.Universal.admits {question with hyps := []} then stripped := stripped + 1
  unless stripped == 8 do failed "stripped contexts"
  for x in [0,1,2,128,4294967295] do execution p x multi
  if multi then switchProof p f
  else
    changes p f
    branchProof p f

def main (args : List String) : IO Unit := do
  let [a,b] := args | failed "expected two Core programs"
  check a false
  check b true
  IO.println ("22 branch goals proved, 10 matched returns, 30 matched limits, " ++
    "22 false claims, 16 missing contexts and 16 decoded edits rejected, " ++
    "28 assumption sets rechecked and 28 false sets rejected")
