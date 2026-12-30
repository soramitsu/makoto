import DataErasedDemand
import ErasedPrinter

/-! Start with the checked assertions emitted by the compiler. Mutate
    individual assertion sites to assumptions in the decoded Core.
    The ordinary verifier must refuse every such edit. The separate
    proof route must prove each affected assertion at its old site. -/
open Makoto.S1 Schema Raw Full Goal Erased.Interleaved
set_option autoImplicit false
set_option maxRecDepth 8192

private def failed {α : Type} (s : String) : IO α := throw (IO.userError s)

private def bytes (p : Schema.Program) : IO (List UInt8) := do
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failed "encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private def revise (mask i : Nat) (wrong : Bool) (k : GhostKind) : GhostKind :=
  match k with
  | .Assert a _ =>
    if mask.testBit i then .Assume (if wrong then {a with kind := .Bool false} else a)
    else k
  | _ => k

private def edit (p : Schema.Program) (mask : Nat) (wrong : Bool) : IO Schema.Program := do
  let some f := p.fns[5]? | failed "entry"
  let some code := f.body | failed "body"
  let some x := code[1]? | failed "first site"
  let .Ghost first := x.kind | failed "first assertion"
  let some proof := code[2]? | failed "second site"
  let .Ghost (.AssertBy aim [a,b,c]) := proof.kind | failed "proof"
  let .If test [yes,left] [no,right] := b.kind | failed "branch"
  let .AssertForall bs guard prop [u,v] := c.kind | failed "quantifier"
  let atSite := fun (i : Nat) (s : GhostStmt) => {s with kind := revise mask i wrong s.kind}
  let cond := {b with kind := .If test [atSite 2 yes,left] [atSite 3 no,right]}
  let all := {c with kind := .AssertForall bs guard prop [atSite 4 u,v]}
  let top := {x with kind := .Ghost (revise mask 0 wrong first)}
  let scope := {proof with kind := .Ghost (.AssertBy aim [atSite 1 a,cond,all])}
  let g := {f with body := some ((code.set 1 top).set 2 scope)}
  return {p with fns := p.fns.set 5 g}

private def ordered (p : Schema.Program) (rows : Table.Rows) : IO (List String) := do
  let mut lines := []
  for (i,count) in [(5,12),(6,1)] do
    let some (j,gs) := rows[i]? | failed "missing row"
    let some f := p.fns[i]? | failed "missing body"
    unless i == j && gs.length == count do failed "goal count"
    lines := lines ++ [s!"function {i}"] ++ erasedRows p f gs
  return lines

def main (args : List String) : IO Unit := do
  let [a] := args | failed "expected checked program"
  let bs := (← IO.FS.readBinFile a).data.toList
  let some (p,rows) := Table.verifyEntries bs (fun _ => true) id 64 | failed "original proofs"
  let expected ← ordered p rows
  for line in expected do IO.println line
  for mask in [1:32] do
    let q ← edit p mask false
    let edited ← bytes q
    if (Table.verifyEntries edited (fun _ => true) id 64).isSome then failed "unverified assumption"
    let some (original,extra) := Table.Demand.verify edited id 64 | failed "additional proofs"
    unless (← bytes original) == edited do failed "changed program"
    unless (← ordered original extra) == expected do failed "changed obligations"
    let broken ← bytes (← edit p mask true)
    let some (_,extraBad) := Table.Demand.inspectAt broken id 64 | failed "missing false claim"
    if Erased.Universal.complete extraBad || (Table.Demand.verify broken id 64).isSome then
      failed "accepted false assumption"
  IO.println "13 goals proved, 31 assumption sets rechecked, 31 default rejections and 31 false assumption sets rejected"
