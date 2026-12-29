import DataErasedLittleVerify
import ErasedPrinter
open Makoto.S1 Schema Raw Full Goal Erased.Interleaved
set_option autoImplicit false
set_option maxRecDepth 8192

namespace WriterTest

private def failed {α : Type} (s : String) : IO α := throw (IO.userError s)
private def keep (i : Nat) := i == 20 || i == 21

private def sample (n : Nat) : List UInt8 :=
  (List.range n).map fun i => (3+29*i).toUInt8

private def encoded (k x : Nat) : List UInt8 :=
  (List.range k).map fun i => ((x / 256^i) % 256).toUInt8

private def run (p : Schema.Program) (i k ticks depth : Nat) (ty : IntTy) (x a : Nat) : IO Unit := do
  let xs := sample (k+2)
  let args := Erased.Little.arguments xs a x ty
  let b : Budget := ⟨ticks,depth⟩
  let .success out := Calls.enter p i args b ticks | failed "write"
  let expected := xs.take a ++ encoded k x ++ xs.drop (a+k)
  unless out.value == number (a+k : Nat) .Usize &&
      slot out.memory.live.store 0 == Erased.Little.buffer expected &&
      out.state.ticks == ticks && out.history.length == ticks &&
      (out.history.map (·.saved.length)).max?.getD 0 + 1 == depth do failed "writer result"
  for (budget,n) in [(⟨ticks-1,depth⟩,ticks),(b,ticks-1),(⟨ticks,depth-1⟩,ticks)] do
    let .rejected .limit _ _ := Calls.enter p i args budget n | failed "writer limit"

private def changed (bs : List UInt8) : IO Unit := do
  let some text := String.fromUTF8? ⟨bs.toArray⟩ | failed "encoding"
  let old := "\"ty\":\"U64\",\"value\":\"4294967296\""
  let new := "\"ty\":\"U64\",\"value\":\"4294967295\""
  let bad := (text.replace old new).toUTF8.data.toList
  let some p := Erased.read bad | failed "changed encoding"
  let some rows := Table.inspect Calls.sure (Table.retain p keep) id 64 | failed "changed closure"
  if Erased.Little.complete rows then failed "wrong divisor accepted"
  let args := Erased.Little.arguments (sample 8) 0 4294967296 .U64
  let .success out := Calls.enter p 21 args ⟨77,2⟩ 77 | failed "changed run"
  unless slot out.memory.live.store 0 == Erased.Little.buffer [1,0,0,0,1,0,0,0] do
    failed "wrong divisor did not affect bytes"

def check (bs : List UInt8) : IO Unit := do
  let some (p,_,_) := Erased.Little.verify bs keep id 64 21 8 .U64 | failed "64-bit entry"
  unless (Erased.Little.verify bs keep id 64 20 4 .U32).isSome do failed "32-bit entry"
  let retained := Table.retain p keep
  let some rows := Table.inspect Calls.sure retained id 64 | failed "writer closure"
  if (Table.inspect Calls.values retained id 64).isSome ||
      (Table.inspect Calls.sure (Table.retain p (· == 21)) id 64).isSome then
    failed "missing mutable callee"
  let some le := p.specFns[3]? | failed "missing le"
  let some wrote := p.specFns[12]? | failed "missing wrote"
  for (j,g) in [(3,{le with body := wrote.body}),(12,{wrote with body := le.body})] do
    if Erased.Little.definitions {p with specFns := p.specFns.set j g} then failed "wrong definitions"
  let mut stripped := 0
  for (i,k,ty,ticks,depth,count,laws) in [(20,4,IntTy.U32,31,1,33,1),(21,8,.U64,77,2,19,3)] do
    let some f := p.fns[i]? | failed "function"
    let some gs := rows.lookup i | failed "questions"
    let some reference := Erased.goals p f 64 | failed "body"
    let raw := gs.filter fun g => decide (g.cls ≠ .lemmaLaw)
    unless raw.length == count && gs.length == count+laws &&
        erasedRows p f gs == erasedRows p f reference do failed "row order"
    if i == 20 then
      IO.println "function 20"
      for line in erasedRows p f raw do IO.println line
    if Erased.Little.bound p f (k+1) ty || Erased.Little.bound p f k .U8 ||
        Erased.Little.bound p { f with requires := [] } k ty ||
        Erased.Little.bound p { f with ensures := f.ensures.reverse } k ty then failed "wrong contract"
    for g in gs do
      if Erased.Little.admits {g with claim := .prop false} then failed "false claim"
      if !Erased.Little.admits {g with hyps := []} then stripped := stripped+1
    let mixed : List Nat := if k == 4 then [0x01234567] else [0x0123456789abcdef,4294967295,4294967296]
    for x in ([0,1,255,256,256^k - 1] ++ mixed : List Nat) do
      for a in [0,1,2] do run p i k ticks depth ty x a
  unless stripped == 48 do failed "missing hypotheses"
  changed bs
  IO.println ("56 writer goals proved, 2 verified entries, 42 returns with exact bytes, 126 limits, " ++
    "56 false claims, 48 missing hypotheses, 8 contract edits, 2 changed definitions " ++
    "and a wrong divisor rejected")

end WriterTest

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected prost")
  WriterTest.check (← IO.FS.readBinFile path).data.toList
