import DataCallGuardRefresh
import DataCallGuardCycles

/-! Run the decoded loop with exactly enough fuel and with one step
    missing at the reached swap sites. Also run rejected edits directly
    to check that a stale comparison would allow an alias collision. -/
open Makoto.S1 Schema Raw Full Goal Calls Calls.Separation Local.Pre.StoreView
set_option autoImplicit false

private def failed {α : Type} (why : String) : IO α := throw (IO.userError why)

private def cutoff (bytes : List UInt8) (args : List Value) (depth ticks site : Nat) : IO Unit := do
  match Calls.entryAt 256 bytes 1 args ⟨ticks,depth⟩ 128 with
  | .rejected .limit k t => unless k == site && t == ticks+1 do failed s!"expected {site}, got {k}"
  | _ => failed "loop limit"

private def accepted (positive : Bool) (n limit : Nat) (exit : Guard.Cycles.Exit) : IO Unit := do
  let p := Guard.Cycles.program positive n exit
  let bytes := Guard.Nested.wire p
  let rows := [7,10,11,16].map fun k => (1,some k,1,true)
  unless (Guard.checkedCore bytes 8).isSome && Guard.Nested.rows p == some rows &&
      !Guard.verify p 4 && Guard.verify p 5 && (Scan.checkedCore bytes).isNone do
    failed "loop scan"
  let stop := limit > 0 && exit == .stop
  let leave := limit > 0 && exit == .leave
  let count := if stop || leave then 1 else limit
  let stride := 10 + 2*n
  let ticks := if stop then stride+8 else if leave then stride+6 else (count+1)*stride+1
  for (i,j) in [(0,2),(2,0),(1,1)] do
    let args := Generic.values [7,8,9] i j ++ [Generic.size 0,Generic.size 1,Generic.size limit]
    let xs : List UInt8 := if stop && i != j then [9,8,7] else [7,8,9]
    match Calls.entryAt 256 bytes 1 args ⟨ticks,n+1⟩ 128 with
    | .success out =>
      let slots := out.memory.live.store.locals
      unless out.state.ticks == (if i == j then 5 else ticks) &&
          slots[0]? == some (Generic.array xs) &&
          (i == j || slots[9]? == some (Generic.size count)) do failed "loop result"
    | _ => failed "loop execution"
    if i == j then continue
    for step in [:count] do
      cutoff bytes args (n+1) (step*stride+7+2*n) 7
      cutoff bytes args (n+1) (step*stride+10+2*n) (if positive then 10 else 11)
    if !stop && !leave then cutoff bytes args (n+1) (count*stride+7+2*n) 7
    if !leave then cutoff bytes args (n+1) (ticks-2) 16

private def blocked (p : Program) (typed : Bool) : IO (List UInt8) := do
  let bytes := Guard.Nested.wire p
  unless Calls.accepts Mixed.rule p == typed && (Guard.checkedCore bytes 8).isNone &&
      Guard.Nested.rows p == some [(1,some 4,1,true),(1,some 8,0,false)] do
    failed "destructive transfer"
  return bytes

private def refused (positive : Bool) (zone : Guard.Cycles.Zone) : IO Unit := do
  let runs := match zone with
    | .yes => positive
    | .no => !positive
    | _ => true
  let steps := match zone with
    | .header => 10
    | .body => 11
    | _ => if runs then 9 else 8
  let args := Generic.values [7,8,9] 0 2
  let cast ← blocked (Guard.Cycles.cast positive zone) true
  match Calls.entryAt 256 cast 1 args ⟨steps,2⟩ 128 with
  | .success out =>
    unless out.state.ticks == steps &&
        out.memory.live.store.locals[0]? == some (Generic.array [7,8,9]) do failed "cast result"
  | _ => failed "cast execution"
  for l in [3,4] do
    let bytes ← blocked (Guard.Cycles.collision positive zone l) false
    match Calls.entryAt 256 bytes 1 args ⟨steps,2⟩ 128 with
    | .rejected .invalid 8 t => unless runs && t == steps-1 do failed "collision path"
    | .success out =>
      unless !runs && out.state.ticks == steps &&
          out.memory.live.store.locals[0]? == some (Generic.array [7,8,9]) do failed "skipped write"
    | _ => failed "collision result"

private def refresh : IO Unit := do
  let p := Guard.Swap.Exec.P
  let f := Guard.Swap.Exec.F
  let mut accepted := 0
  let mut equal := 0
  let mut changed := 0
  for positive in [true,false] do
    for l in [3,4] do
      for i in [:3] do
        for j in [:3] do
          if i == j then continue
          let state := Guard.Swap.Exec.state [7,8,9] i j empty
          let initial := Calls.boot f 1 state ⟨20,2⟩
          for src in [1,2,3] do
            let other := 3-i-j
            let value := if src == 3 then Operand.Const (.Int (toString other) .Usize) else .Copy src
            let action := StmtKind.Let l (.Use value)
            let .ok written := Calls.perform p initial action | failed "pair write"
            let known := Guard.Facts.prune (touched action) Guard.Facts.active
            unless known.contains (1,2) && !Guard.Facts.approved known do failed "stale fact"
            let .ok cmp := Calls.perform p written.data (Guard.compare 6 3 4 positive)
              | failed "fresh comparison"
            let .ok took := Calls.perform p cmp.data (.If (.Copy 6) [] []) | failed "fresh branch"
            let fresh := Guard.Facts.learn known 3 4 6 positive took.advice.condition
            let safe := src == 3 || l == src + 2
            if src == 3 then
              unless took.data.live.store.locals[l]? == some (Generic.size other) do
                failed "changed slot"
              changed := changed + 1
            unless Guard.Facts.approved fresh == safe && fresh.contains (1,2) do
              failed "incorrect separation"
            if safe then accepted := accepted + 1 else equal := equal + 1
  unless accepted == 48 && equal == 24 && changed == 24 do failed "pair count"
  IO.println "Refreshed 48 swap rows including 24 changed indices. Refused 72 stale pairs and 24 aliases."

def main : IO Unit := do
  for positive in [true,false] do
    for n in [1,3] do
      for limit in [0,3] do
        for exit in [Guard.Cycles.Exit.fall,.next,.stop,.leave] do accepted positive n limit exit
    for zone in [Guard.Cycles.Zone.header,.body,.yes,.no] do refused positive zone
  IO.println "Guarded loops: 16 programs, 64 ordered rows, 96 runs and 232 exact step limits."
  IO.println "Refused 8 casts and 16 possible writes across headers, bodies and switch arms. Direct runs hit 12 collisions."
  refresh
