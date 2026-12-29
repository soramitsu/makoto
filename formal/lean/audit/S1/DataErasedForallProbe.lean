import DataErasedForallVerify
import ErasedPrinter
open Makoto.S1 Schema Raw Full Goal Erased.Interleaved
set_option autoImplicit false
set_option maxRecDepth 8192

private def failed {α : Type} (s : String) : IO α := throw (IO.userError s)

private def keep (i : Nat) := [5,6].contains i

private def observed (s : Calls.State) :=
  (s.live.fid,s.live.store.locals,s.live.store.retired,s.saved.map (·.fid),s.room)

private def run (p : Schema.Program) (i ticks depth : Nat) (x : UInt32) : IO Unit := do
  let work := if x == 0 then ticks else ticks+1
  let b : Budget := ⟨ticks,depth⟩
  let args := Erased.argument x
  let q := Table.table p
  let .success a := Calls.enter p i args b work | failed "original"
  let .success d := Calls.enter q i args b work | failed "projection"
  unless a.value == bit true && d.value == a.value && a.state.ticks == ticks &&
      d.state.ticks == ticks && a.history.length == work &&
      a.history.map observed == d.history.map observed &&
      (a.history.map (·.saved.length)).max?.getD 0 + 1 == depth do failed "execution"
  for (budget,n) in [(⟨ticks-1,depth⟩,work),(b,work-1),(⟨ticks,depth-1⟩,work)] do
    let .rejected .limit site tick := Calls.enter p i args budget n | failed "limit"
    let .rejected .limit site' tick' := Calls.enter q i args budget n | failed "projection limit"
    unless site == site' && tick == tick' do failed "changed limit"

private def rejected (p : Schema.Program) (i : Nat) (f : Func) (changes : List Block) : IO Unit := do
  for changed in changes do
    let q := { p with fns := p.fns.set i {f with body := some changed} }
    let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode q) | failed "encode"
    let bytes := (List.range n).map fun j => (w >>> (8*j)).toUInt8
    let some decoded := Erased.read bytes | failed "invalid edit"
    if (Erased.Universal.verify bytes keep id 64 6 .U32).isSome then failed "bad closure accepted"
    let .success out := Calls.enter decoded 6 (Erased.argument 1) ⟨16,2⟩ 17 | failed "edited execution"
    unless out.value == bit true do failed "proof affected result"

private def snapshots (p : Schema.Program) : IO Unit := do
  let some f := p.fns[6]? | failed "relay"
  let some code := f.body | failed "relay body"
  let some x := code[3]? | failed "snapshot site"
  let .Ghost (.Let dst v) := x.kind | failed "snapshot"
  let .View inner := v.kind | failed "array view"
  let some init := code[2]? | failed "initialization"
  let change := fun (t : Ty) =>
    code.set 3 { x with kind := .Ghost (.Let dst {v with kind := .View {inner with ty := t}}) }
  let before := (code.set 2 x).set 3 init
  let after := code.take 3 ++ (code.drop 4).take 2 ++ [x] ++ code.drop 6
  let some gs := Erased.goals p {f with body := some after} 64 | failed "moved snapshot"
  if gs.all Erased.Universal.admits then failed "lost overwrite"
  rejected p 6 f [before,after,change (.Array (.Int .U32) 3),change (.Array (.Int .U8) 2),
    code.set 3 {x with kind := .Ghost (.Let 3 v)},code.set 7 x]

private def edits (p : Schema.Program) : IO Unit := do
  let some f := p.fns[5]? | failed "tested"
  let some code := f.body | failed "body"
  let some x := code[1]? | failed "range"
  let .Ghost (.AssertForall bs _ a [inside]) := x.kind | failed "local assertion"
  let some y := code[2]? | failed "nested"
  let .Ghost (.AssertForall [i,j] _ b proof) := y.kind | failed "dependent range"
  let some z := code[4]? | failed "guard"
  let .Ghost (.AssertForall ts (some c) d steps) := z.kind | failed "source guard"
  let bad := { a with kind := .Bool false }
  let edit := fun (n : Nat) (stmt : Stmt) (k : GhostKind) =>
    code.set n { stmt with kind := .Ghost k }
  let changes := [
    edit 1 x (.AssertForall [] none a [inside]),
    edit 1 x (.AssertForall bs none bad [inside]),
    edit 1 x (.AssertForall bs none a [{ inside with kind := .Assert bad .Auto }]),
    edit 1 x (.AssertForall bs none a [{ inside with kind := .Assume a }]),
    edit 2 y (.AssertForall [j,i] none b proof),
    edit 4 z (.AssertForall ts none d steps),
    edit 4 z (.AssertForall ts (some c) bad steps)]
  rejected p 5 f changes

private def fixture (bs : List UInt8) : IO Unit := do
  let some (p,rows) := Table.generate bs keep id 64 | failed "generate"
  unless Erased.Universal.complete rows && !Table.validRows rows do failed "question checker"
  let mut missing := 0
  let mut reads := 0
  for (i,count,ticks,depth) in [(5,9,7,1),(6,4,16,2)] do
    let some f := p.fns[i]? | failed "function"
    let some gs := rows.lookup i | failed "questions"
    unless gs.length == count && (Erased.Universal.verify bs keep id 64 i .U32).isSome do
      failed "verification"
    IO.println s!"function {i}"
    for row in erasedRows p f gs do IO.println row
    for g in gs do
      if Erased.Universal.admits { g with claim := .prop false } then failed "false claim"
      if Erased.Snapshot.reads g then
        reads := reads+1
        let .bin .eq (.get _ a idx) _ := g.claim | failed "read claim"
        let noRange := g.hyps.filter fun t => decide (t ≠ Erased.Snapshot.bounds a idx)
        let noFill := g.hyps.filter fun t => (Erased.Snapshot.sizeOfFill t).isNone
        for hyps in [noRange,noFill] do
          if Erased.Universal.admits { g with hyps } then failed "unjustified read"
      if !Erased.Universal.admits { g with hyps := [] } then missing := missing+1
    for x in ([0,1,255,256,4294967295] : List UInt32) do run p i ticks depth x
  unless reads == 1 && missing == 10 do failed s!"missing hypotheses {missing}"
  edits p
  snapshots p

private def prost (bs : List UInt8) : IO Unit := do
  let some p := Erased.read bs | failed "proST"
  for (i,count) in [(21,19),(47,25)] do
    let some f := p.fns[i]? | failed "function"
    let some gs := Erased.goals p f 64 | failed s!"proST {i}"
    let original := gs.filter fun g => decide (g.cls ≠ .lemmaLaw)
    unless original.length == count && gs.length == count+3 && (Goal.goals p f).isNone do
      failed "proST goals"
    IO.println s!"function {i}"
    for row in erasedRows p f original do IO.println row

def main (args : List String) : IO Unit := do
  let [path,lib] := args | failed "expected ghostforall and proST"
  fixture (← IO.FS.readBinFile path).data.toList
  prost (← IO.FS.readBinFile lib).data.toList
  IO.println ("13 goals proved, 2 verified entries, 10 matched returns, 30 matched limits, " ++
    "13 false claims, 10 missing contexts, 2 unsupported reads and 13 decoded edits rejected, " ++
    "44 proST rows")
