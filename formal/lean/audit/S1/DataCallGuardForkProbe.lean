import DataCallGuardFork

/-! Exercise both outer comparisons and both choices of a nested branch.
    The checker must see calls in both arms even when the runtime skips
    one. A failed guard must still be visible in the generated row. -/
open Makoto.S1 Schema Raw Full Goal Calls Calls.Separation Local.Pre.StoreView
set_option autoImplicit false

private def failed {α : Type} (why : String) : IO α := throw (IO.userError why)

private def accepted (positive join : Bool) (n : Nat) : IO Unit := do
  let p := Guard.Fork.program positive join false n
  let bytes := Guard.Nested.wire p
  let expected := (Guard.Fork.sites join).map fun site => (1,some site,1,true)
  unless (Guard.checkedCore bytes 8).isSome && Guard.Nested.rows p == some expected &&
      (Guard.checkedCore bytes 3).isNone && !Guard.verify p 4 && Guard.verify p 5 &&
      (Scan.checkedCore bytes).isNone do
    failed "nested branch scan"
  let steps := 9 + 2*n + if join then 1 else 0
  for (i,j) in [(0,2),(2,0),(1,1)] do
    let args := Generic.values [7,8,9] i j
    let ys : List UInt8 := if i == j || join then [7,8,9] else [9,8,7]
    match Calls.entryAt 256 bytes 1 args ⟨steps,n+1⟩ 128 with
    | .success out =>
      unless out.state.ticks == (if i == j then 5 else steps) &&
          out.memory.live.store.locals[0]? == some (Generic.array ys) do failed "branch result"
    | _ => failed "branch run"
    if i == j then continue
    let site := (if i < j then 6 else 11) + if positive then 1 else 4
    let before := 7 + if positive then 0 else 2*n
    match Calls.entryAt 256 bytes 1 args ⟨before,n+1⟩ 128 with
    | .rejected .limit k t => unless k == site && t == before+1 do failed "branch site"
    | _ => failed "missing branch cutoff"
    if join then
      match Calls.entryAt 256 bytes 1 args ⟨steps-2,n+1⟩ 128 with
      | .rejected .limit 16 t => unless t == steps-1 do failed "join ticks"
      | _ => failed "missing join cutoff"

private def blocked (p : Program) (valid : Bool) : IO (List UInt8) := do
  let bytes := Guard.Nested.wire p
  unless Calls.accepts Mixed.rule p == valid && (Guard.checkedCore bytes 8).isNone &&
      Guard.Nested.rows p == some [(1,some 4,1,true),(1,some 7,0,false)] do
    failed "destructive branch leaked a fact"
  return bytes

private def unchanged (bytes : List UInt8) (ticks : Nat) : IO Unit := do
  match Calls.entryAt 256 bytes 1 (Generic.values [7,8,9] 0 2) ⟨12,2⟩ 128 with
  | .success out =>
    unless out.state.ticks == ticks &&
        out.memory.live.store.locals[0]? == some (Generic.array [7,8,9]) do failed "clean arm result"
  | _ => failed "clean arm refused by machine"

private def barriers (positive yes : Bool) : IO Unit := do
  let cast ← blocked (Guard.Fork.castArm positive yes) true
  unchanged cast (if positive == yes then 9 else 8)
  for loan in [true,false] do
    for l in [3,4] do
      let bytes ← blocked (Guard.Fork.collision positive loan yes l) false
      if positive != yes then unchanged bytes 8
      else
        match Calls.entryAt 256 bytes 1 (Generic.values [7,8,9] 0 2) ⟨12,2⟩ 128 with
        | .rejected .invalid 7 t =>
          unless t == (if loan then 10 else 9) do failed "branch collision ticks"
        | _ => failed "missing branch collision"

def main : IO Unit := do
  for positive in [true,false] do
    for join in [true,false] do
      for depth in [1,3] do accepted positive join depth
      let moved := Guard.Fork.program positive join true 2
      if (Guard.goals moved 8).isSome || Guard.verify moved 8 then failed "moved condition"
      barriers positive join
  IO.println "Nested branches: 8 programs, 36 ordered rows, 24 runs, 24 step limits."
  IO.println "Refused 4 moved conditions, 4 casts and 16 possible writes. Direct runs hit 8 collisions."
