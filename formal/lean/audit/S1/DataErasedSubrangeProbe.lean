import DataErasedCurrencyBytes
import ErasedPrinter

open Makoto.S1 Schema Raw Full Goal Erased.Interleaved
set_option autoImplicit false
set_option maxRecDepth 8192

private def failed {α : Type} (s : String) : IO α := throw (IO.userError s)

private def buffer (xs : List UInt8) := Value.node .array (xs.map fun x => number x.toNat .U8)

private def observed (s : Calls.State) :=
  (s.live.fid,s.live.store.locals,s.live.store.retired,s.saved.map (·.fid),s.room)

private def run (p : Schema.Program) (m extra : Nat) : IO Unit := do
  let digits := (toString (m/100)).toUTF8.data.toList
  let text := digits ++ [46,(48 + m%100 / 10).toUInt8,(48 + m%10).toUInt8]
  let suffix := (List.range extra).map fun i => (160+i).toUInt8
  let args := [number m .U128,buffer (List.replicate text.length 255 ++ suffix)]
  let q := Table.table p
  let .success a := Calls.enter p 10 args ⟨4000,64⟩ 5000 | failed "format"
  let depth := (a.history.map (·.saved.length)).max?.getD 0 + 1
  let ticks := a.state.ticks
  let work := a.history.length
  let b : Budget := ⟨ticks,depth⟩
  let .success exactRun := Calls.enter p 10 args b work | failed "exact cost"
  let .success r := Calls.enter q 10 args b work | failed "projection"
  unless a.value == number text.length .Usize && r.value == a.value &&
      slot a.memory.live.store 1 == buffer (text ++ suffix) &&
      r.state.ticks == ticks && exactRun.history.map observed == r.history.map observed &&
      a.history.all (fun s => s.live.fid != 10 ||
        (slot s.live.store 6 == empty && slot s.live.store 18 == empty)) do failed "output"
  for (budget,fuel) in [(⟨ticks-1,depth⟩,work),(b,work-1),(⟨ticks,depth-1⟩,work)] do
    let .rejected .limit i j := Calls.enter p 10 args budget fuel | failed "limit"
    let .rejected .limit u v := Calls.enter q 10 args budget fuel | failed "projection limit"
    unless i == u && j == v do failed "failure location"

private def altered (p : Schema.Program) (f : Func) (g : Obligation) : IO Unit := do
  let v := Table.Shapes.slot g
  let q := Erased.Subrange.afterWrite (v 6) (v 18) (v 19) (v 17) (v 22) (v 23) 2
  for fact in q.facts do
    if Erased.Subrange.accepts {g with hyps := g.hyps.filter (fun x => decide (x ≠ fact))} then
      failed "accepted missing hypothesis"
  for bad in [{g with claim := .prop false},{g with cls := .assertion},
      {g with binders := g.binders.reverse}] do
    if Erased.Subrange.accepts bad then failed "accepted changed question"
  let some body := f.body | failed "format body"
  let some x := body[23]? | failed "site"
  let .Ghost (.Let dst spec) := x.kind | failed "binding"
  let .SeqSubrange src lo hi := spec.kind | failed "subrange"
  let .Binary op left right := hi.kind | failed "upper bound"
  let change := fun k a b c =>
    let item := {x with kind := .Ghost (.Let k {spec with kind := .SeqSubrange a b c})}
    {f with body := some (body.set 23 item)}
  for bad in [change 6 src lo hi,change 1 src lo hi,change dst {src with ty := .Seq (.Int .U16)} lo hi,
      change dst src lo {hi with kind := .Local dst}] do
    if (Erased.goals p bad 64).isSome then failed "accepted malformed slice"
  for upper in ["2","4"] do
    let bad := change dst src lo {hi with kind := .Binary op left {right with kind := .Int upper}}
    let some rows := Erased.goals p bad 64 | failed "edited bounds generation"
    let [claim] := rows.filter fun t => decide (t.site = some 23 ∧ t.cls = .specWf)
      | failed "changed question lost"
    if Erased.Subrange.accepts claim then failed "unexpected upper bound"

private def equations (p : Schema.Program) (f : Func) : IO Unit := do
  for i in [:9] do
    let some spec := p.specFns[i]? | failed "spec slot"
    let bad := {spec with body := {spec.body with kind := .Int "0"}}
    if Erased.Currency.definitions {p with specFns := p.specFns.set i bad} then
      failed "changed specification"
  for i in [:5] do
    if Erased.Currency.signature p {f with ensures := f.ensures.eraseIdx i} then
      failed "missing guarantee"
  for bad in [{f with requires := []},{f with params := f.params.reverse},
      {f with mayDiverge := true}] do
    if Erased.Currency.signature p bad then failed "altered entry"

private def invalid (gs : List Obligation) (i : Nat) : IO Unit := do
  let missing := gs.filter fun g => !Erased.Currency.proves {g with hyps := []}
  let expected := if i == 10 then 47 else if i == 15 then 10 else 25
  unless missing.length == expected do failed "context dependence"
  for g in gs do
    if Erased.Currency.proves {g with claim := .prop false} then failed "false obligation"
    let unknown := Term.all 1 .MathInt (.app 9 (.cons (.var (.bound 1)) .nil))
    if Erased.dependsOn Erased.Currency.supported {g with hyps := unknown :: g.hyps} then
      failed "unsupported function below quantifier"

def main (args : List String) : IO Unit := do
  let [path] := args | failed "expected Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some (p,f,_) := Erased.Currency.inspect bs 64 | failed "currency verifier"
  equations p f
  let keep := fun i => [10,15,16].contains i
  let level := fun i => if i == 10 then 1 else 0
  let q := Table.retain p keep
  let some rows := Table.inspect (Calls.sureWith true) q level 64 | failed "format and callees"
  unless Erased.Currency.checks rows do failed "incomplete proof"
  unless ((Erased.Subrange.remaining rows).map (fun r => r.2.length)).sum == 103 do
    failed "unexpected remaining obligations"
  unless ((Erased.Formatter.remaining rows).map (fun r => r.2.length)).sum == 36 do
    failed "unexpected unproved questions"
  for (i,count,laws) in [(10,46,9),(15,11,6),(16,27,5)] do
    let some f := p.fns[i]? | failed "body"
    let some (_,gs) := rows[i]? | failed "row"
    unless (Erased.goals p f 64).isSome do failed "erased"
    invalid gs i
    let original := gs.filter (fun g => decide (g.cls ≠ .lemmaLaw))
    unless original.length == count && gs.length == count+laws do failed "row count"
    if i == 10 then
      let [goal] := gs.filter (fun g => decide (g.site = some 23 ∧ g.cls = .specWf)) | failed "bounds goal"
      unless Erased.Subrange.accepts goal do failed "prefix bounds"
      altered p f goal
    if i != 15 then
      let checked := original.filter Erased.Formatter.proved
      let openSites := (original.filter fun g => !Erased.Formatter.proved g).map (·.site)
      let expected := if i == 10 then [25] else [11,14,15,16]
      unless openSites == expected.map some do failed "open formatter sites"
      let missing := checked.filter fun g => !Erased.Formatter.proved {g with hyps := []}
      unless missing.length == (if i == 10 then 39 else 19) do failed "missing contexts"
      for g in checked do
        if Erased.Formatter.proved {g with claim := .prop false} then failed "false claim"
      IO.println s!"function {i}"
      for row in erasedRows p f original do IO.println row
  for m in [1,5,99,100,700,1250,99999,100000,340282366920938463463374607431768211455] do
    for extra in [0,3] do run p m extra
  IO.println ("73 format and writer goals, 14 added laws, 68 ordinary goals proved, " ++
    "18 matched returns, 54 matched limits and 14 rejected edits, " ++
    "68 false claims and 58 missing contexts rejected")
  IO.println ("104 monetary obligations proved under 9 checked definitions, " ++
    "104 false claims, 82 missing contexts, 104 unsupported calls, " ++
    "9 changed definitions and 8 changed declarations rejected")
