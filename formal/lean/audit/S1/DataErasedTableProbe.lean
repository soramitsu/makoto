import DataErasedShapes
import ErasedPrinter
open Makoto.S1 Schema Raw Full Goal
open Erased.Interleaved
set_option autoImplicit false

private def failed {α : Type} (s : String) : IO α := throw (IO.userError s)

private def read (path : String) : IO (List UInt8) := do
  return (← IO.FS.readBinFile path).data.toList

private def observed (s : Calls.State) :=
  (s.live.fid,s.live.store.locals,s.live.store.retired,s.saved.map (·.fid),s.room)

private def advice (a : Advice) :=
  (a.condition,a.arm,a.valid,a.failed,a.moreTasks,a.switches,a.folded)

private def compare (p : Schema.Program) (i : Nat) (args : List Value)
    (ticks work depth : Nat) (result : Bool) : IO Unit := do
  let b : Budget := ⟨ticks,depth⟩
  let .success a := Calls.enter p i args b work | failed s!"original {i} did not return"
  let .success d := Calls.enter (Table.table p) i args b work | failed "projection"
  unless a.value == bit result && d.value == a.value && a.state.ticks == ticks &&
      d.state.ticks == ticks && a.history.length == work &&
      a.choices.map advice == d.choices.map advice &&
      a.history.map observed == d.history.map observed do failed "changed execution"
  unless (a.history.map (·.saved.length)).max?.getD 0 + 1 == depth do failed "stack depth"
  for (budget,n) in [(⟨ticks-1,depth⟩,work),(b,work-1),(⟨ticks,depth-1⟩,work)] do
    let .rejected .limit site tick := Calls.enter p i args budget n | failed s!"expected limit at {i}"
    let .rejected .limit site' tick' := Calls.enter (Table.table p) i args budget n | failed "changed failure"
    unless site == site' && tick == tick' do failed "wrong failure location"

private def emitRows (p : Schema.Program) (rows : Table.Rows)
    (expected : List (Nat × Nat × Nat)) : IO Unit := do
  let mut seen := []
  for (i,gs) in rows do
    if gs.isEmpty then continue
    let some f := p.fns[i]? | failed "missing declaration"
    let original := gs.filter fun g => decide (g.cls ≠ .lemmaLaw)
    seen := (i,original.length,gs.length - original.length)::seen
    if [41,42,44].contains i then
      let some old := Erased.goals p f 64 | failed "missing prior caller goals"
      unless erasedRows p f old == erasedRows p f original do failed "changed caller rows"
    else
      IO.println s!"function {i}"
      for s in erasedRows p f original do IO.println s
  unless seen.reverse == expected do failed "changed row counts"

private def keep (i : Nat) := [5,6,7].contains i

private def checks (p : Schema.Program) (rows : Table.Rows) : IO Unit := do
  let active := Table.retain p keep
  if Calls.accepts Calls.values active || !Table.validRows rows then failed "wrong static judgment"
  for slots in [[6,7],[5,7],[7]] do
    if (Table.inspect Calls.values (Table.retain p (slots.contains ·)) id 64).isSome then
      failed "accepted missing callee"
  if (Table.inspect Calls.values active (fun _ => 0) 64).isSome ||
      (Table.inspect Calls.values active id 0).isSome then failed "unchecked recursion or fuel"
  let some gs := rows.lookup 6 | failed "missing relay"
  let [g] := gs.filter fun g => decide (g.cls = .postcondition) | failed "postcondition"
  unless g.hyps.length == 5 && !Erased.scalar g do failed "expected chained equality"
  for h in [1,2,3] do
    if Table.decideGoal { g with hyps := g.hyps.eraseIdx h } then failed "broken equality"

private def exercise (path : String) : IO Unit := do
  let bs ← read path
  let some (p,rows) := Table.generate bs keep id 64 | failed "missing fixture"
  emitRows p rows [(5,4,1),(6,4,1),(7,4,1)]
  checks p rows
  for (i,ticks,extra) in [(5,4,1),(6,8,1),(7,22,2)] do
    let some _ := Table.verify bs keep id 64 i .U32 | failed "refused fixture"
    for x in ([0,1,2,17,2147483648,4294967295] : List UInt32) do
      compare p i (Erased.argument x) ticks (if x == 0 then ticks else ticks+extra) (i-4) true
  let some text := String.fromUTF8? ⟨bs.toArray⟩ | failed "fixture encoding"
  for (a,b) in [("\"lemma\":0","\"lemma\":1"),("\"Fn\":5","\"Fn\":7"),
      ("\"Bool\":true","\"Bool\":false"),("\"Int\":\"1\"","\"Int\":\"0\"")] do
    let changed := (text.replace a b).toUTF8.data.toList
    unless bs != changed && (Erased.read changed).isSome do failed "missing valid edit"
    if (Table.verify changed keep id 64 7 .U32).isSome then failed s!"accepted edit {a}"

private def inspectSigned (p : Schema.Program) (rows : Table.Rows) : IO Unit := do
  if Table.validRows rows || !Table.Shapes.complete rows || !Table.Shapes.definitions p then
    failed "signed rows or specification bodies"
  let some zz := p.specFns[14]? | failed "missing encoder"
  let some unzz := p.specFns[15]? | failed "missing decoder"
  for (i,wrong) in [(14,{ zz with body := unzz.body }),(15,{ unzz with body := zz.body })] do
    if Table.Shapes.definitions { p with specFns := p.specFns.set i wrong } then
      failed "wrong specification body"
  let mut assumptions := 0
  for (_,gs) in rows do
    for g in gs do
      if Table.Shapes.admits { g with claim := .prop false } then failed "false claim"
      if !Table.Shapes.admits { g with hyps := [] } then assumptions := assumptions + 1
  unless assumptions == 59 do failed "missing hypotheses"

private def changedResult (bs : List UInt8) (slots : List Nat) : IO Unit := do
  let some text := String.fromUTF8? ⟨bs.toArray⟩ | failed "prost encoding"
  let bad := text.replace "\"op\":\"Eq\",\"rhs\":{\"Copy\":0}" "\"op\":\"Ne\",\"rhs\":{\"Copy\":0}"
  let some (p,rows) := Table.generate bad.toUTF8.data.toList (slots.contains ·) id 64
    | failed "malformed comparison edit"
  if Table.Shapes.complete rows then failed "changed return accepted"
  for i in [41,42,44] do
    let some gs := rows.lookup i | failed "missing changed body"
    if gs.all Table.Shapes.admits then failed "changed postcondition"
    let ty := if i == 41 then IntTy.I64 else .I32
    let .success out := Calls.enter p i [number 0 ty] ⟨24,2⟩ 26 | failed "comparison edit"
    unless out.value == bit false do failed "unchanged comparison"

private def roundtrips (path : String) : IO Unit := do
  let slots := [9,10,11,12,15,17,41,42,44]
  let bs ← read path
  let some (p,rows) := Table.generate bs (slots.contains ·) id 64 | failed "prost"
  emitRows p rows [(9,8,0),(10,7,0),(11,8,0),(12,7,0),(15,11,0),(17,7,0),
    (41,11,0),(42,11,0),(44,8,0)]
  inspectSigned p rows
  changedResult bs slots
  for i in [41,42,44] do
    let ty := if i == 41 then IntTy.I64 else .I32
    let some (_,f,_) := Table.Shapes.verify bs (slots.contains ·) id 64 i ty | failed "signed entry"
    unless Table.accepts f ty && !Table.accepts f .U32 do failed s!"wrong entry {i}"
    let m : Int := if i == 41 then 2^63 else 2^31
    for x in [-m,-2,-1,0,1,2,m-1] do
      let ticks := (if x < 0 then 23 else 18) - (if i == 44 then 1 else 0)
      compare p i [number x ty] ticks (ticks+2) 2 true

def main (paths : List String) : IO Unit := do
  let [source,prost] := paths | failed "missing inputs"
  exercise source
  roundtrips prost
  IO.println ("93 proved, 6 verified entries, 39 matched returns, 117 matched limits, " ++
    "12 fixture controls, 78 false claims, 59 missing hypotheses, 2 exchanged bodies " ++
    "and 3 changed returns rejected")
