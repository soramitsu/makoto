import DataErasedMatchCalls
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
    (ticks work depth : Nat) (result : Bool) (limits : Bool := true) : IO Unit := do
  let b : Budget := ⟨ticks,depth⟩
  let .success a := Calls.enter p i args b work | failed s!"original {i} did not return"
  let .success d := projected p i args b work | failed "projection"
  unless a.value == bit result && d.value == a.value && a.state.ticks == ticks &&
      d.state.ticks == ticks && a.history.length == work &&
      a.choices.map advice == d.choices.map advice &&
      a.history.map observed == d.history.map observed do failed "changed execution"
  if limits then
    for (budget,n) in [(⟨ticks-1,depth⟩,work),(b,work-1),(⟨ticks,depth-1⟩,work)] do
      let .rejected .limit site tick := Calls.enter p i args budget n | failed s!"expected limit at {i}"
      let .rejected .limit site' tick' := projected p i args budget n | failed "changed failure"
      unless site == site' && tick == tick' do failed "wrong failure location"

private def exercise (path : String) : IO Unit := do
  let bs ← read path
  let some (p,f,body) := Erased.Interleaved.verify bs 5 64 | failed "new checker refused"
  if (Erased.prepare bs 5 64).isSome || Static.function p f || (Goal.goals p f).isSome then
    failed "unexpected old coverage"
  let some gs := Erased.goals p f 64 | failed "missing rows"
  let original := gs.filter fun g => decide (g.cls ≠ .lemmaLaw)
  unless body.length == 7 && (body.takeWhile Erased.ghost).isEmpty &&
      gs.length == 10 && original.length == 8 do failed "coverage"
  IO.println "function 5"
  for row in erasedRows p f original do IO.println row
  for x in ([0,1,2,17,2147483648,4294967295] : List UInt32) do
    let ticks := if x == 0 then 8 else 7
    let work := if x == 0 then 10 else 8
    let args := Erased.argument x
    let .success out := Full.enter p 5 args ⟨ticks,1⟩ work | failed "single frame"
    unless out.value == bit true && out.state.ticks == ticks && out.history.length == work do
      failed "single-frame result"
    compare p 5 args ticks work 1 true

private def roundtrips (path : String) : IO Unit := do
  let some p := Erased.read (← read path) | failed "prost"
  for i in [41,42,44] do
    let ty := if i == 41 then IntTy.I64 else .I32
    let m : Int := if i == 41 then 2^63 else 2^31
    for x in [-m,-2,-1,0,1,2,m-1] do
      let ticks := (if x < 0 then 23 else 18) - (if i == 44 then 1 else 0)
      compare p i [number x ty] ticks (ticks+2) 2 true

def main (paths : List String) : IO Unit := do
  let source::prost::changes := paths | failed "missing inputs"
  exercise source
  roundtrips prost
  unless changes.length == 8 do failed "missing controls"
  for (path,i) in changes.zipIdx do
    let bs ← read path
    let some p := Erased.read bs | failed "noncanonical edit"
    if (Erased.Interleaved.verify bs 5 64).isSome then failed s!"unverified edit {i}"
    compare p 5 (Erased.argument 0) 8 10 1 (i != 6) false
    compare p 5 (Erased.argument 1) 7 8 1 (i != 7) false
  IO.println "27 matched returns, 81 matched limits, 8 rejected edits and 16 edited runs"
