import DataErasedVarintVerify
open Makoto.S1 Schema Raw Full Goal Erased.Interleaved Erased.Varint
set_option autoImplicit false
set_option maxRecDepth 8192

namespace FieldProbe

private def failed {α : Type} (s : String) : IO α := throw (IO.userError s)

private def run (p : Program) (k : Nat) (v : UInt64) : IO Nat := do
  let args := arguments k v
  let .success done := Calls.enter p 47 args ⟨900,3⟩ 1500 | failed s!"run {k} {v}"
  let ticks := done.state.ticks
  unless done.value == bit true && done.history.length ≥ ticks &&
      (done.history.map (·.saved.length)).max? == some 2 do failed "round trip"
  let fuel := done.history.length
  let .success exactRun := Calls.enter p 47 args ⟨ticks,3⟩ fuel | failed s!"exact {k} {ticks} {fuel}"
  unless exactRun.value == bit true do failed "wrong result"
  for (budget,n) in [(⟨ticks-1,3⟩,fuel),(⟨ticks,2⟩,fuel),(⟨ticks,3⟩,fuel-1)] do
    let .rejected .limit _ _ := Calls.enter p 47 args budget n | failed s!"limit {k} {ticks} {fuel} {n}"
  return ticks

private def changed (bs : List UInt8) : IO Unit := do
  let some text := String.fromUTF8? ⟨bs.toArray⟩ | failed "encoding"
  let old := "\"ty\":\"U64\",\"value\":\"8\"}}}}}}},\"site\":20"
  let new := "\"ty\":\"U64\",\"value\":\"7\"}}}}}}},\"site\":20"
  let bad := (text.replace old new).toUTF8.data.toList
  let some (p,_,gs) := Erased.generate bad 47 64 | failed "changed encoding"
  if gs.all admits then failed "wrong multiplier accepted"
  let .success out := Calls.enter p 47 (arguments 16 128) ⟨900,3⟩ 900 | failed "changed run"
  unless out.value == bit false do failed "changed run did not fail"

def test (bs : List UInt8) : IO Unit := do
  let some (p,f,_,gs,rows) := check bs 64 | failed "verification"
  unless gs.length == 28 && (gs.filter (fun g => decide (g.cls = .lemmaLaw))).length == 3 do
    failed "caller obligations"
  let mut count := 0
  for (i,n) in [(7,59),(8,31),(23,13),(30,14),(31,32),(47,28)] do
    let some found := rows.lookup i | failed "table"
    unless found.length == n do failed "callee questions"
    if i != 47 then count := count + n
  unless count == 149 do failed "pending callees"
  let mut rejected := 0
  for g in gs do
    if admits {g with claim := .prop false} then failed "false claim"
    if !admits {g with hyps := []} then rejected := rejected + 1
  unless rejected == 28 do failed s!"stripped {rejected}"
  if entry (project p) {f with requires := []} ||
      entry (project p) {f with ensures := []} then failed "absent contract"
  for i in used do
    let some fn := p.specFns[i]? | failed "missing definition"
    let some other := p.specFns[if i == 2 then 4 else 2]? | failed "missing alternate"
    let edited := p.specFns.set i {fn with body := other.body}
    if definitions {p with specFns := edited} then failed "wrong specification equation"
  let mut ticks : List Nat := []
  for (k,v) in [(1,0),(15,127),(16,128),(2047,16383),(2048,16384),
      (262143,2097151),(262144,2097152),(33554431,268435455),(33554432,268435456),
      (1,34359738368),(2,4398046511104),(3,562949953421312),(4,72057594037927936),
      (5,9223372036854775808),(536870911,18446744073709551615)] do
    ticks := (← run p k v)::ticks
  unless ticks.length == 15 && ticks.min? == some 185 && ticks.max? == some 828 do
    failed "execution envelope"
  changed bs

end FieldProbe

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected prost Core")
  FieldProbe.test (← IO.FS.readBinFile path).data.toList
  IO.println ("28 caller goals proved, 149 callee goals pending, 15 returns, 45 limits, " ++
    "28 false claims, 28 missing contexts, 2 missing contracts, 11 exchanged definitions " ++
    "and a wrong multiplier rejected")
