import DataErasedReserved

/-! Replay real release files against seven decoded ghost programs.
    Corrupt the arithmetic witness separately from its identity. -/
open Makoto.S1 Schema Raw Full Goal Erased.Interleaved NativeProof
open Table.Receipts
set_option autoImplicit false
set_option maxRecDepth 65536

private def failed {α : Type} (s : String) : IO α := throw (IO.userError s)

private def loopEdits (p : Schema.Program) (base : List UInt8) (files : List (List File)) : IO Unit := do
  let some f := p.fns[6]? | failed "function"
  let some [init,x,exit] := f.body | failed "expected loop"
  let .While [head] test [inv] [dec] [a,call,b,c,d] flag := x.kind | failed "loop shape"
  let .Ghost (.AssertBy aim [inner]) := a.kind | failed "loop proof"
  let .Call dst _ args ghosts := call.kind | failed "loop call"
  let .Let slot (.Binary op lhs _) := c.kind | failed "decrement"
  let .Let whereAt _ := head.kind | failed "loop test"
  let frozen := {c with kind := .Let slot (.Binary op lhs (.Const (.Int "0" .U32)))}
  let skipped := {head with kind := .Let whereAt (.Use (.Const (.Bool false)))}
  let recursive := {call with kind := .Call dst (.Fn 6) args ghosts}
  let falseAim := {aim with kind := .Bool false}
  let bad := {a with kind := .Ghost (.AssertBy falseAim [inner])}
  let trust := {a with kind := .Ghost (.AssertBy aim [{inner with kind := .Assume falseAim}])}
  let make := fun (t : Stmt) (i : Clause) (ranking : List Spec) (proof callee sub : Stmt) =>
    let loop := {x with kind := .While [t] test [i] ranking [proof,callee,b,sub,d] flag}
    {p with fns := p.fns.set 6 {f with body := some [init,loop,exit]}}
  let stuck := make head inv [dec] a call frozen
  let short := make skipped inv [dec] a call c
  for q in [stuck,short,make head inv [] a call c,make head inv [dec] a recursive c,
      make head inv [dec] bad call c,make head inv [dec] trust call c,
      make head {inv with prop := falseAim} [dec] a call c] do
    let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode q) | failed "encoding"
    let bytes := (List.range n).map fun j => (w >>> (8*j)).toUInt8
    unless (Erased.read bytes).isSome do failed "changed loop undecodable"
    if (verify bytes base id 64 files).isSome then failed "changed loop accepted"
  let inputs := [number 3 .U32]
  let .rejected .limit .. := Calls.enter stuck 6 inputs ⟨32,2⟩ 46 | failed "stalled loop"
  let .success r := Calls.enter short 6 inputs ⟨32,2⟩ 46 | failed "skipped loop"
  unless r.value == number 3 .U32 do failed "unchanged result"

private def bindingEdits (p : Schema.Program) (base : List UInt8) (files : List (List File)) : IO Unit := do
  let some f := p.fns[5]? | failed "function"
  let some [a,b,c,d,e,h,i,r] := f.body | failed "bindings"
  let .Ghost (.Let flagSlot predTerm) := b.kind | failed "predicate"
  let .Ghost (.Let x nextTerm) := c.kind | failed "sum"
  let .Ghost (.Let y later) := d.kind | failed "second sum"
  let .Ghost (.AssertBy prop [inner,claim]) := e.kind | failed "scope"
  let .Let innerDest innerRhs := inner.kind | failed "local"
  let .Ghost (.Assert goal hint) := h.kind | failed "assertion"
  let changed := {inner with kind := .Let innerDest {innerRhs with kind := .Int "0"}}
  let edits := [(1,{b with kind := .Ghost (.Let flagSlot {predTerm with kind := .Bool true})}),
    (2,{c with kind := .Ghost (.Let x {nextTerm with kind := .Int "0"})}),
    (3,{d with kind := .Ghost (.Let y {later with kind := .Int "3"})}),
    (4,{e with kind := .Ghost (.AssertBy prop [changed,claim])}),
    (5,{h with kind := .Ghost (.Assert {goal with kind := .Bool false} hint)}),
    (7,{r with kind := .Return (some (.Const (.Int "0" .U32)))})]
  for (j,replacement) in edits do
    let body := [a,b,c,d,e,h,i,r].set j replacement
    let q := {p with fns := p.fns.set 5 {f with body := some body}}
    let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode q) | failed "encoding"
    let bytes := (List.range n).map fun k => (w >>> (8*k)).toUInt8
    unless (Table.Reserved.assemble bytes id 64).isSome do
      failed "binding mutation lost goals"
    if (Table.Reserved.verify bytes base id 64 files).isSome then failed "false binding accepted"

private def divisorEdits (p : Schema.Program) (base : List UInt8) (files : List (List File)) : IO Unit := do
  let some f := p.fns[5]? | failed "function"
  let some [a,b,c,r] := f.body | failed "bindings"
  let [pre] := f.requires | failed "requires"
  let .Binary .Gt y floor := pre.prop.kind | failed "positivity"
  let .Ghost (.Let src copy) := a.kind | failed "copy"
  let .Ghost (.Assert claim hint) := b.kind | failed "claim"
  let .Ghost (.Let dst quotientTerm) := c.kind | failed "quotient"
  let .Binary .Div lhs rhs := quotientTerm.kind | failed "division"
  let weak := {pre with prop := {pre.prop with kind := .Binary .Ge y floor}}
  let changed := {a with kind := .Ghost (.Let src {copy with kind := .Local 0})}
  let wrong := {b with kind := .Ghost (.Assert {claim with kind := .Bool false} hint)}
  let divide := fun t => {c with kind := .Ghost (.Let dst {quotientTerm with kind := .Binary .Div lhs t})}
  let body := fun x y z => {f with body := some [x,y,z,r]}
  for g in [{f with requires := [weak]},body changed b c,body a wrong c,
      body a b (divide lhs),body a b (divide {rhs with kind := .Int "0"})] do
    let q := {p with fns := p.fns.set 5 g}
    let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode q) | failed "encode"
    let bytes := (List.range n).map fun k => (w >>> (8*k)).toUInt8
    let some (_,rows) := Table.Reserved.assemble bytes id 64 | failed "lost divisor obligations"
    unless rows.map (·.2.length) == files.map List.length do failed "lost divisor row"
    if (Table.Reserved.verify bytes base id 64 files).isSome then failed "unguarded division"

private def check (path : String) (functions total : Nat) (loop : Bool := false)
    (bindings : Bool := false) (divisor : Bool := false) : IO Unit := do
  let dir := System.FilePath.mk path
  let read := fun file => do return (← IO.FS.readBinFile (dir / file)).data.toList
  let core ← read "core.json"
  let base ← read "base"
  let mut proof : List (List File) := []
  for (line,i) in (← IO.FS.lines (dir / "counts")).toList.zipIdx do
    let some count := line.toNat? | failed "count"
    let mut row := []
    for j in [:count] do
      row := row ++ [⟨← read s!"{i}.{j}.goal",← read s!"{i}.{j}.cert"⟩]
    proof := proof ++ [row]
  let replay := if bindings || divisor then Table.Reserved.verify else verify
  let some (p,rows) := replay core base id 64 proof | failed "receipt replay"
  unless p.fns.length == functions && proof.flatten.length == total do failed "coverage"
  if loop then loopEdits p base proof
  if bindings then bindingEdits p base proof
  if divisor then divisorEdits p base proof
  let some (first::second::rest) := proof[5]? | failed "function"
  let some (_,g::_) := rows[5]? | failed "goal"
  let some c := EvidenceRead.read first.bytes | failed "receipt"
  let zero := {c with weights := c.weights.map (·.map fun _ => 0)}
  let damaged := {first with bytes := EvidenceWire.render zero}
  unless binds base c.id damaged && !Package.files.check damaged.bytes g do failed "zero weights"
  let replace := fun (x : File) => proof.set 5 (x::second::rest)
  let altered := fun (e : EvidenceReplay.Cert) => replace {first with bytes := EvidenceWire.render e}
  for bad in [proof.dropLast,proof ++ [[]],proof.set 5 (second::rest),
      proof.set 5 (first::first::second::rest),proof.set 5 (second::first::rest),
      replace damaged,replace {first with bytes := first.bytes ++ [0]},
      replace {first with goal := first.goal.reverse},
      altered {c with id := c.id ++ "0"},altered {c with base := c.base.reverse},
      altered {c with goal := c.goal.reverse},altered {c with profile := "makoto-linear/3"}] do
    if (replay core base id 64 bad).isSome then failed "accepted edited file table"
  if (replay (core ++ [0]) base id 64 proof).isSome then failed "changed program"
  if (replay core base.reverse id 64 proof).isSome then failed "changed base"

def main (args : List String) : IO Unit := do
  let [a,b,c,d,e,f,g] := args | failed "expected seven release tables"
  check a 8 10
  check b 7 4
  check c 8 11
  check d 8 11
  check e 8 9 true
  check f 7 6 false true
  check g 7 3 false false true
  IO.println ("54 native receipts verified in seven programs, " ++
    "84 table edits, 14 input edits, 7 loop edits, 6 binding edits and 5 divisor edits rejected")
