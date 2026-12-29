import DataErasedDemand
import ErasedPrinter

/-! Compare ordered loop obligations on compiled bytes. Check step,
    depth, and engine fuel boundaries with a direct call on each pass. -/
open Makoto.S1 Schema Raw Full Goal Erased.Interleaved
set_option autoImplicit false
set_option maxRecDepth 8192

private def failed {α : Type} (s : String) : IO α := throw (IO.userError s)

private def observed (s : Calls.State) :=
  (s.live.fid,s.live.store.locals,s.live.store.retired,s.saved.map (·.fid),s.room)

private def run (p : Schema.Program) (x : Nat) : IO Unit := do
  let inputs := [number x .U32]
  let depth := if x == 0 then 1 else 2
  let b : Budget := ⟨5+9*x,depth⟩
  let work := 7 + 13*x
  let q := Table.table p
  let .success a := Calls.enter p 6 inputs b work | failed "original"
  let .success r := Calls.enter q 6 inputs b work | failed "projected"
  unless a.value == number 0 .U32 && a.value == r.value && a.state.ticks == b.steps &&
      r.state.ticks == b.steps && a.history.length == work &&
      a.history.map observed == r.history.map observed &&
      (a.history.map (·.saved.length)).max?.getD 0 + 1 == depth do failed "loop result"
  for (budget,fuel) in [(⟨b.steps-1,depth⟩,work),(b,work-1),(⟨b.steps,depth-1⟩,work)] do
    let .rejected .limit i j := Calls.enter p 6 inputs budget fuel | failed "limit"
    let .rejected .limit u v := Calls.enter q 6 inputs budget fuel | failed "projected limit"
    unless i == u && j == v do failed "loop limit"

def main (args : List String) : IO Unit := do
  let [path] := args | failed "expected Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some (p,rows) := Table.assemble (Calls.sureWith true) bs (fun _ => true) id 64
    | failed "whole loop"
  let some loop := p.fns[6]? | failed "entry"
  if (Goal.goals p loop).isSome then failed "ordinary generator changed"
  for (i,count) in [(5,2),(6,7)] do
    let some f := p.fns[i]? | failed "body"
    let some (_,gs) := rows[i]? | failed "row"
    unless gs.length == count do failed "loop goal count"
    IO.println s!"function {i}"
    for line in erasedRows p f gs do IO.println line
  for x in [0,1,2,3,5,8,31] do run p x
  IO.println "9 loop goals, 7 matched returns and 21 matched limits"
