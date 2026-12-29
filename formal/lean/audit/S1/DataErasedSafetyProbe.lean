import DataErasedSafety
import ErasedPrinter
open Makoto.S1 Schema Raw Full Goal Erased.Interleaved
set_option autoImplicit false
set_option maxRecDepth 8192

private def failed {α : Type} (s : String) : IO α := throw (IO.userError s)

private def keep (i : Nat) := i == 5

private def controls (p : Schema.Program) (f : Func) : IO Unit := do
  let some code := f.body | failed "retry body"
  let some proof := code[1]? | failed "proof"
  let .Ghost (.AssertBy a [s]) := proof.kind | failed "local proof"
  let some call := code[3]? | failed "call"
  let .Call dst fn args ghosts := call.kind | failed "call kind"
  let no := {a with kind := .Bool false}
  let change := fun (j : Nat) (x : Stmt) (k : StmtKind) =>
    {f with body := some (code.set j {x with kind := k})}
  let wrong := fun (c : Clause) => {c with prop := no}
  for bad in [{f with mayDiverge := false},{f with ensures := f.ensures.map wrong},
      change 1 proof (.Ghost (.AssertBy no [s])),
      change 1 proof (.Ghost (.AssertBy a [{s with kind := .Assume a}])),
      change 3 call (.Call dst (.Fn 6) args ghosts),
      change 3 call (.Call dst fn [.Value (.Const (.Int "7" .U32))] ghosts)] do
    let q := {p with fns := p.fns.set 5 bad}
    let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode q) | failed "encode"
    let bs := (List.range n).map fun j => (w >>> (8*j)).toUInt8
    unless (Erased.read bs).isSome do failed "invalid edited bytes"
    if (Table.verifyEntries bs keep id 64).isSome then failed "accepted unexpected entry"

private def sweep (p : Schema.Program) : IO Unit := do
  let q := Table.table (Table.retain p keep)
  let mut accepted := 0
  let mut limited := 0
  for x in [0,1,2,4294967295] do
    let vs := [number x .U32]
    for d in [0:5] do
      for t in [0:18] do
        for fuel in [0:23] do
          let b : Budget := ⟨t,d⟩
          let left := Calls.enter p 5 vs b fuel
          let right := Calls.enter q 5 vs b fuel
          match left,right with
          | .success out,.success other =>
            unless x == 0 && out.value == number 0 .U32 && other.value == out.value &&
                out.state.ticks == 4 && other.state.ticks == 4 do failed "wrong result"
            accepted := accepted + 1
          | .rejected .limit j k,.rejected .limit l m =>
            unless j == l && k == m do failed "limit changed"
            if x != 0 && d > 0 && t >= 4*d && fuel >= 5*d then
              unless j == 5 && k == 4*d do failed "depth site"
            limited := limited + 1
          | _,_ => failed "unexpected result"
  unless accepted == 1064 && limited == 7216 do failed "resource sweep"

def main (args : List String) : IO Unit := do
  let [path] := args | failed "expected Core file"
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some (p,rows) := Table.verifyEntries bytes keep id 64 | failed "recursive entry"
  unless (Table.verifyEntries bytes (fun _ => true) id 64).isSome do failed "whole table"
  if (Table.verifyAll bytes id 64).isSome then failed "recursive accepted as total"
  let some f := p.fns[5]? | failed "retry"
  let some (_,gs) := rows[5]? | failed "missing rows"
  unless gs.length == 4 && f.mayDiverge do failed "recursive rows"
  IO.println "function 5"
  for row in erasedRows p f gs do IO.println row
  let mut stripped := 0
  for g in gs do
    if Erased.Universal.admits {g with claim := .prop false} then failed "false claim"
    if !Erased.Universal.admits {g with hyps := []} then stripped := stripped + 1
  unless stripped == 3 do failed "stripped contexts"
  controls p f
  sweep p
  IO.println ("4 recursive goals proved, 1064 matched returns, 7216 matched limits, " ++
    "4 false claims, 3 missing contexts, 6 decoded edits and a totality claim rejected")
