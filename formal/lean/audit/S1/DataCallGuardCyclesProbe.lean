import DataCallGuardFlowRoutes
import DataCallGuardFlowExamples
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

private def flowResult (limit : Nat) (tail : Bool) : List UInt8 :=
  let (a,b,c) : UInt8 × UInt8 × UInt8 :=
    match limit % 3 with
    | 0 => (7,8,9)
    | 1 => (8,9,7)
    | _ => (9,7,8)
  if tail then [c,b,a] else [b,a,c]

private def flowSuccess (bytes : List UInt8) (n limit : Nat) (fresh : Bool) (r : Nat) : IO Unit := do
  let args := Generic.values [7,8,9] 0 1 ++ [Generic.size 2,Generic.size r,Generic.size limit,Generic.size 0,Generic.size 1]
  let base := (limit+1)*(6+2*n)+10
  let ticks := if fresh then (if r == 1 then base+1 else base+3) else base
  let expected := Generic.array (flowResult limit (!fresh || r == 2))
  match Calls.entryAt 256 bytes 1 args ⟨ticks,n+1⟩ 256 with
  | .success out =>
    let slots := out.memory.live.store.locals
    unless out.state.ticks == ticks && slots[0]? == some expected &&
        slots[11]? == some (Generic.size limit) &&
        slots[14]? == some (Generic.size (if fresh then r else 2)) do failed "flow result"
  | _ => failed "flow run"
  cutoff bytes args (n+1) (ticks-1) 22

private def flowRefused (bytes : List UInt8) (n site : Nat) : IO Unit := do
  let args := Generic.values [7,8,9] 0 1 ++ [Generic.size 2,Generic.size 1,Generic.size 2,Generic.size 0,Generic.size 1]
  match Calls.entryAt 256 bytes 1 args ⟨200,n+1⟩ 256 with
  | .rejected .invalid k _ => unless site == k do failed "wrong collision"
  | _ => failed "missing collision"

private def flows : IO Unit := do
  let mut accepted := 0
  let mut rejected := 0
  let mut runs := 0
  let mut collisions := 0
  for first in [true,false] do
    for inner in [true,false] do
      for n in [1,3] do
        for m in [Guard.Flow.Edit.keep,.fresh,.stale,.side,.back,.wrong] do
          let p := Guard.Flow.exampleCore first inner n m
          let bytes := Guard.Nested.wire p
          let safe := m == .keep || m == .fresh
          unless Calls.accepts Mixed.rule p && Guard.Flow.rows p == some (Guard.Flow.expected m) &&
              (Guard.Flow.checkedCore bytes 24).isSome == safe && !Guard.Flow.verify p 4 &&
              !Guard.verify p 24 do failed "flow checker"
          if safe then
            accepted := accepted + 1
            for limit in [0,1,3] do
              for r in [0,1,2] do
                flowSuccess bytes n limit (m == .fresh) r
                runs := runs + 1
          else
            rejected := rejected + 1
            if m != .side || first then
              flowRefused bytes n (if m == .back || m == .side then 13 else 20)
              collisions := collisions + 1
  unless accepted == 16 && rejected == 32 && runs == 144 && collisions == 28 do failed "flow counts"
  IO.println "Checked two index pairs in 16 programs, 144 runs and 144 cutoffs. Refused 32 edits with 28 collisions."


private def routedRun (bytes : List UInt8) (n limit : Nat) (leave : Bool) : IO Unit := do
  let args := Generic.values [7,8,9] 0 1 ++
    [Generic.size 2,Generic.size 1,Generic.size limit,Generic.size 0,Generic.size 1]
  let stop := leave && limit > 0
  let ticks := if stop then 23 + 2*n else 16 + 2*n + limit*(10+2*n)
  let xs := if stop then [7,8,9] else flowResult limit true
  match Calls.entryAt 256 bytes 1 args ⟨ticks,n+1⟩ 256 with
  | .success out =>
    let slots := out.memory.live.store.locals
    unless out.state.ticks == ticks && slots[0]? == some (Generic.array xs) &&
        slots[11]? == some (Generic.size (if stop then 1 else limit)) do failed "routed result"
  | _ => failed "routed run"
  cutoff bytes args (n+1) (ticks-1) 22

private def routes : IO Unit := do
  let mut ok := 0
  let mut edits := 0
  let mut hits := 0
  for first in [true,false] do
    for inner in [true,false] do
      for n in [1,3] do
        for leave in [true,false] do
          for mode in [Guard.Flow.ChangeAt.clean,.left,.right,.jump,.depth] do
            let p := Guard.Flow.routed first inner n leave mode
            let bytes := Guard.Nested.wire p
            unless Calls.accepts Mixed.rule p == (mode != .depth) &&
                (Guard.Flow.checkedCore bytes 24).isSome == (mode == .clean) &&
                !Guard.Flow.verify p 4 do failed "routed checker"
            if mode == .clean then
              unless Guard.Flow.rows p == some Guard.Flow.routeRows do failed "routed rows"
              ok := ok + 1
              for limit in [0,1,3] do routedRun bytes n limit leave
            else
              edits := edits + 1
              if mode == .jump || (mode == .left && inner) || (mode == .right && !inner) then
                flowRefused bytes n (if mode == .jump && leave then 20 else if inner then 23 else 24)
                hits := hits + 1
  unless ok == 16 && edits == 64 && hits == 32 do failed "routed counts"
  IO.println "Nested switches checked 16 programs, 80 rows, 48 runs and 48 exact cutoffs. Refused 64 edits with 32 collisions."

def main : IO Unit := do
  for positive in [true,false] do
    for n in [1,3] do
      for limit in [0,3] do
        for exit in [Guard.Cycles.Exit.fall,.next,.stop,.leave] do accepted positive n limit exit
    for zone in [Guard.Cycles.Zone.header,.body,.yes,.no] do refused positive zone
  IO.println "Guarded loops: 16 programs, 64 ordered rows, 96 runs and 232 exact step limits."
  IO.println "Refused 8 casts and 16 possible writes across headers, bodies and switch arms. Direct runs hit 12 collisions."
  refresh
  flows
  routes
