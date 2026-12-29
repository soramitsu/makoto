import DataErasedOriginal
import ErasedPrinter
open Makoto.S1 Schema Raw Full Goal Erased.Interleaved
set_option autoImplicit false
set_option maxRecDepth 8192

private def failed {α : Type} (s : String) : IO α := throw (IO.userError s)

private def observed (s : Calls.State) :=
  (s.live.fid,s.live.store.locals,s.live.store.retired,s.saved.map (·.fid),s.room)

private def run (p : Schema.Program) (i ticks depth : Nat) (args : List Value)
    (result : Value) (changed : Value) : IO Unit := do
  let b : Budget := ⟨ticks,depth⟩
  let q := Table.table p
  let .success a := Calls.enter p i args b ticks | failed "original"
  let .success d := Calls.enter q i args b ticks | failed "projection"
  unless a.value == result && a.memory.live.store.locals[0]? == some changed &&
      d.value == a.value && d.memory.live.store.locals == a.memory.live.store.locals &&
      a.state.ticks == ticks && d.state.ticks == ticks && a.history.length == ticks &&
      a.history.map observed == d.history.map observed &&
      (a.history.map (·.saved.length)).max?.getD 0 + 1 == depth do failed "contract execution"
  for (budget,n) in [(⟨ticks-1,depth⟩,ticks),(b,ticks-1),(⟨ticks,depth-1⟩,ticks)] do
    let .rejected .limit site tick := Calls.enter p i args budget n | failed "limit"
    let .rejected .limit site' tick' := Calls.enter q i args budget n | failed "projection limit"
    unless site == site' && tick == tick' do failed "changed limit"

private def encode (q : Schema.Program) : IO (List UInt8) := do
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode q) | failed "encode"
  let bs := (List.range n).map fun j => (w >>> (8*j)).toUInt8
  unless (Erased.read bs).isSome do failed "changed bytes"
  return bs

private def controls (bs : List UInt8) (p : Schema.Program) : IO Unit := do
  if (Table.verifyAll bs (fun _ => 0) 64).isSome then failed "bad order"
  if (Table.verifyAll bs id 0).isSome then failed "no fuel"
  let some f := p.fns[5]? | failed "exchange"
  let some g := p.fns[6]? | failed "relay"
  let some main := p.fns[7]? | failed "main"
  let some xf := f.body | failed "exchange body"
  let some xg := g.body | failed "relay body"
  let some xm := main.body | failed "main body"
  let some put := xf[2]? | failed "write"
  let some finish := xf[3]? | failed "return"
  let some call := xg[0]? | failed "nested call"
  let some outer := xm[1]? | failed "main call"
  let .Call dst fn [_mut,x,y] ghost := call.kind | failed "arguments"
  let .Call out top [dest,first,_] extra := outer.kind | failed "outer arguments"
  let putAt := fun (i : Nat) (func : Func) => {p with fns := p.fns.set i func}
  let wrong := fun (c : Clause) => {c with prop := {c.prop with kind := .Bool false}}
  let call' := {call with kind := .Call dst fn [.Value (.Copy 0),x,y] ghost}
  let outer' := {outer with kind := .Call out top [dest,first,.Value (.Const (.Int "3" .U32))] extra}
  let miss := {put with kind := .Assign ⟨0,[]⟩ (.Copy 0)}
  let ret := {finish with kind := .Return (some (.Copy 0))}
  for q in [putAt 5 {f with requires := []},putAt 6 {g with requires := []},
      putAt 5 {f with ensures := f.ensures.map wrong},putAt 6 {g with ensures := g.ensures.map wrong},
      putAt 5 {f with body := some (xf.set 2 miss)},putAt 5 {f with body := some (xf.set 3 ret)},
      putAt 5 {f with body := none},putAt 6 {g with body := some (xg.set 0 call')},
      putAt 7 {main with body := some (xm.set 1 outer')},putAt 7 {main with mayDiverge := true}] do
    if (Table.verifyAll (← encode q) id 64).isSome then failed "accepted changed program"
  let trim := fun (i : Nat) => decide (i < 7)
  unless (Table.verifyEntries bs trim id 64).isSome do failed "retained pair"
  let hidden := {outer with kind := .Drop ⟨0,[]⟩}
  let changed ← encode (putAt 7 {main with body := some (xm.set 1 hidden)})
  let some (q,rows) := Table.assemble (Calls.sureWith true) changed trim id 64 | failed "hidden body"
  unless Erased.Universal.complete rows && wide q != wide (Table.table (Table.retain q trim)) do
    failed "missing width change"
  if (Table.verifyEntries changed trim id 64).isSome then failed "changed slice width"

def main (args : List String) : IO Unit := do
  let [path] := args | failed "expected Core file"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some (p,rows) := Table.verifyAll bs id 64 | failed "all entries"
  let mut seen := 0
  let mut stripped := 0
  for (i,gs) in rows do
    let some f := p.fns[i]? | failed "missing function"
    if f.body.isNone then continue
    IO.println s!"function {i}"
    for row in erasedRows p f gs do IO.println row
    for g in gs do
      seen := seen + 1
      if Erased.Universal.admits {g with claim := .prop false} then failed "false claim"
      if !Erased.Universal.admits {g with hyps := []} then stripped := stripped + 1
  unless seen == 10 && stripped == 9 do failed "row count"
  let u := fun x => number x .U32
  for (old,new) in [(0,1),(1,0),(37,37),(4294967295,0),(0,4294967295)] do
    run p 5 4 1 [u old,u new,u new] (u old) (u new)
    run p 6 8 2 [u old,u new,u new] (u old) (u new)
  run p 7 12 3 [] (number 0 .U8) (u 2)
  controls bs p
  IO.println ("10 goals proved, 3 entries, 11 matched returns, 33 matched limits, " ++
    "10 false claims, 9 missing contexts, 10 decoded edits, 2 bad bounds and a width change rejected")
