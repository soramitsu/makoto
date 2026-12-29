import DataErasedSourceProof
import ErasedPrinter

/-! Proof trees nested under executable branches, including a direct
    call in one arm and another executable conditional in the other. -/
open Makoto.S1 Schema Raw Full Goal Erased.Interleaved
set_option autoImplicit false
set_option maxRecDepth 8192

private def failed {α : Type} (s : String) : IO α := throw (IO.userError s)

private def observed (s : Calls.State) :=
  (s.live.fid,s.live.store.locals,s.live.store.retired,s.saved.map (·.fid),s.room)

private def execution (p : Schema.Program) (x : Int) : IO Unit := do
  let args := [number x .U32]
  let q := Table.table p
  let depth := if x == 0 then 2 else 1
  let steps := if x == 0 then 8 else 6
  let work := if x == 1 then 6 else 8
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

def main (args : List String) : IO Unit := do
  let [a] := args | failed "expected Core"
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
  for x in [0,1,2,128,4294967295] do execution p x
  changes p f
  IO.println ("11 branch goals proved, 5 matched returns, 15 matched limits, " ++
    "11 false claims, 8 missing contexts and 8 decoded edits rejected")
