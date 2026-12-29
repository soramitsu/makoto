import DataErasedDivide
import ErasedPrinter

/-! Compare compiled proof-local division and remainder obligations with
    their original question order. Both examples execute with reserved
    scalar slots and preserve the same runtime observations. -/
open Makoto.S1 Schema Raw Full Goal Erased.Interleaved
set_option autoImplicit false
set_option maxRecDepth 8192

private def failed {α : Type} (s : String) : IO α := throw (IO.userError s)

private def observed (s : Calls.State) :=
  (s.live.fid,s.live.store.locals,s.live.store.retired,s.saved.map (·.fid),s.room)

private def run (p : Schema.Program) (steps slots : Nat) (x y : Int) : IO Unit := do
  let args := [number x .U32,number y .U32]
  let b : Budget := ⟨steps,1⟩
  let q := Table.table p
  let .success a := Calls.enter p 5 args b steps | failed "original"
  let .success r := Calls.enter q 5 args b steps | failed "projected"
  unless a.value == number x .U32 && a.value == r.value &&
      a.state.ticks == steps && r.state.ticks == steps && a.history.length == steps &&
      a.history.map observed == r.history.map observed &&
      a.history.all (fun t => t.live.store.locals.drop 2 == List.replicate slots empty) do
    failed "unexpected proof effects"
  for (budget,fuel) in [(⟨steps-1,1⟩,steps),(b,steps-1),(⟨steps,0⟩,steps)] do
    let .rejected .limit i j := Calls.enter p 5 args budget fuel | failed "limit"
    let .rejected .limit u v := Calls.enter q 5 args budget fuel | failed "projection limit"
    unless i == u && j == v do failed "changed limit"

private def reject (p : Schema.Program) (f : Func) : IO Unit := do
  let some [a,b,c,d,r] := f.body | failed "statements"
  let .Ghost (.Let i div) := a.kind | failed "quotient"
  let .Ghost (.Let j rem) := b.kind | failed "remainder"
  let .Ghost (.AssertBy aim [inner,proof]) := c.kind | failed "scope"
  let .Let dst dup := inner.kind | failed "copy"
  let zero := fun (x : Spec) => match x.kind with
    | .Binary op lhs rhs => {x with kind := .Binary op lhs {rhs with kind := .Int "0"}}
    | _ => x
  let changed := {inner with kind := .Let dst (zero dup)}
  let body := fun x y z => {f with body := some [x,y,z,d,r]}
  for g in [{f with requires := []},body {a with kind := .Ghost (.Let i (zero div))} b c,
      body a {b with kind := .Ghost (.Let j (zero rem))} c,
      body a b {c with kind := .Ghost (.AssertBy aim [changed,proof])}] do
    let q := {p with fns := p.fns.set 5 g}
    let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode q) | failed "encode"
    let bytes := (List.range n).map fun k => (w >>> (8*k)).toUInt8
    let some (_,rows) := Table.Reserved.assemble bytes id 64 | failed "lost malformed obligations"
    let some (_,gs) := rows[5]? | failed "goals"
    unless gs.length == 9 && gs.any (fun h => h.cls == .specWf && !Erased.Divisor.accepts h) do
      failed "missing nonzero failure"
    if (Erased.Divisor.verify bytes id 64).isSome then failed "accepted unguarded divisor"

private def check (path : String) (extended : Bool) : IO Unit := do
  let bs := (← IO.FS.readBinFile path).data.toList
  let some (p,rows) := Erased.Divisor.verify bs id 64 | failed "binding package"
  let some f := p.fns[5]? | failed "function"
  let some (_,gs) := rows[5]? | failed "goals"
  let sites := if extended then [0,1,2,3,5] else [2]
  let duties := gs.filter (·.cls == .specWf)
  unless gs.length == (if extended then 9 else 2) && duties.filterMap (·.site) == sites do
    failed "definedness order"
  for i in [5,6] do
    let some item := p.fns[i]? | failed "function"
    let some (_,questions) := rows[i]? | failed "row"
    IO.println s!"function {i}"
    for row in erasedRows p item questions do IO.println row
    for g in questions do
      if Erased.Divisor.accepts {g with claim := .prop false} then failed "false claim"
  if extended then
    unless (duties.map (·.binders.length)) == [2,3,4,4,4] do failed "captured local"
    for g in duties do
      let facts := g.hyps.filter fun t => match t with
        | .bin .gt .. => false
        | _ => true
      if Erased.Divisor.accepts {g with hyps := facts} then failed "missing premise"
    reject p f
  let q := Erased.Binding.runtime p
  for (x,y) in [(0,1),(42,5),(2147483648,42),(4294967295,4294967295)] do
    run q (if extended then 5 else 4) (if extended then 3 else 2) x y

def main (args : List String) : IO Unit := do
  let [a,b] := args | failed "expected two programs"
  check a true
  check b false
  IO.println ("13 goals, 6 definedness checks, 8 returns, 24 limits, " ++
    "13 false claims, 5 missing premises and 4 unguarded programs rejected")
