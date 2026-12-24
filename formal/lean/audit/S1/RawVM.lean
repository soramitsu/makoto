import RawPackage
import RawVisibility

open Makoto.S1 NativeProof CoreJson Schema Raw

private structure Row where
  tid : Nat
  fid : Nat
  depth : Nat
  mode : Nat
  pc : Nat
  site : Nat
  action : Nat
  choice : Nat

private def row : J → Option Row
  | .arr [.nat i,.nat f,.nat d,.nat m,.nat n,.nat s,.nat a,.nat c] => some ⟨i,f,d,m,n,s,a,c⟩
  | _ => none

private def mark : Mark → Nat
  | .next => 0 | .loop => 1 | .enter => 2 | .call => 3 | .ret => 4 | .brk => 5
  | .cont => 6 | .yield => 7 | .pop => 8 | .wait => 9 | .descend => 10 | .fail => 11

private def matchesPC (r : Row) (s : Config Window) : Bool :=
  s.live.fid == r.fid && s.saved.length + 1 == r.depth &&
  match s.live.stack with
  | .block w :: _ =>
    r.mode == 0 && r.pc == w.pc && r.site == ((w.body[w.pc]?).map (·.site)).getD 0
  | .loop l ph _ :: _ =>
    r.pc == 0 && r.site == l.site && r.mode == (match ph with | .top => 1 | .head => 2 | .body => 3)
  | _ => false

private def child (s : Config Window) : Option Nat := do
  let .block w :: _ := s.live.stack | none
  let .Spawn _ i _ := (← w.body[w.pc]?).kind | none
  return i

private def code : Status → Option Nat
  | .returned => some 0
  | .abort .unreachable => some 1
  | .abort .steps => some 2
  | .abort .depth => some 3
  | _ => none

/-- Only branch values, scheduler choices and primitive switch flags are
    taken from the run. PCs, frames and the tick count are recomputed. -/
private def replay (p : Program) (b : Budget) (out ticks : Nat) (rs : List Row) : Bool := Id.run do
  let some entry := p.entry | return false
  let some first := beginAt machine p entry | return false
  let mut tasks : Nat → Option (Config Window) := fun i => if i == 1 then some first else none
  let mut next := 2
  let mut scheduled : Option Nat := some 1
  let mut total := 0
  let mut done := none
  for r in rs do
    if done.isSome || (scheduled.isSome && scheduled != some r.tid) then return false
    let some state := tasks r.tid | return false
    let s := {state with ticks := total}
    if !matchesPC r s then return false
    let a : Advice := {
      condition := if r.mode == 2 then r.action == 2 else r.choice == 0,
      arm := r.choice, switches := r.action == 7, moreTasks := r.action == 9, folded := r.action == 10}
    let e := step machine p b a s
    if mark e.mark != r.action then return false
    total := e.state.ticks
    let saved := tasks
    tasks := fun i => if i == r.tid then (if continuing e.status then some e.state else none) else saved i
    if let some fid := child s then
      if continuing e.status then
        let some started := beginAt machine p fid | return false
        let prior := tasks
        let fresh := next
        tasks := fun i => if i == fresh then some started else prior i
        next := next+1
    match e.status with
    | .running => scheduled := some r.tid
    | .switched => scheduled := none
    | .returned => if r.tid == 1 then done := some 0 else scheduled := none
    | .abort _ =>
      let some k := code e.status | return false
      done := some k
  return done == some out && total == ticks


private def checks (p : Program) (bytes : List UInt8) : IO Unit := do
  let some i := p.entry | throw (IO.userError "missing entry")
  let some s := beginAt machine p i | throw (IO.userError "missing body")
  let b := Budget.mk 5000 128
  let choices (q : Config Block) : List Advice :=
    match q.live.stack with
    | .block (⟨.If ..,_,_⟩::_)::_ => [{condition := false},{condition := true}]
    | _ => [{}]
  let ok : Policy := ⟨choices,fun t => t.live.fid == i && t.saved.isEmpty⟩
  unless Raw.test bytes i b ok 256 do throw (IO.userError "control policy")
  let test := fun π => Raw.check p b π 256 (erase machine s)
  if test {ok with choices := fun _ => []} || test {ok with post := fun _ => false} ||
      Raw.check p b ok 0 (erase machine s) then throw (IO.userError "accepted bad policy")
  let slots : Ownership.Slots Nat := fun j => if j == 6 then some 7 else none
  let use := Ownership.operands (fun _ => none) slots
  let some ([7,7],tail) := use [.Copy 6,.Move 6] | throw (IO.userError "move")
  if (tail 6).isSome || (use [.Move 6,.Move 6]).isSome || (use [.Move 6,.Copy 6]).isSome ||
    Ownership.trim [1,3,5,8] [3] != [8,5,1] then throw (IO.userError "ownership order")
  let idx : Ownership.Indices := fun _ => none
  let a : Place := ⟨0,[.Field 1]⟩
  let data : Ownership.Layout Nat := fun _ => some 17
  let c := Ownership.rustDrop idx a data
  let m := Ownership.release idx a data
  unless c (0,[1]) == some 17 && m (0,[1]) == none && m (0,[2]) == some 17 &&
    Ownership.replace idx a m data (0,[1]) == some 17 do throw (IO.userError "projected drop")

private def inspect (folder : System.FilePath) (name : String) : IO Unit := do
  let bytes := (← IO.FS.readBinFile (folder/(name ++ ".json"))).data.toList
  let some p := Raw.decode bytes | throw (IO.userError s!"Core {name}")
  if name == "transfer" then checks p bytes
  let some (.arr runs) := Raw.json (← IO.FS.readBinFile (folder/(name ++ ".runs"))).data.toList |
    throw (IO.userError s!"observations {name}")
  let mut total := 0
  for run in runs do
    let .arr [.nat steps,.nat depth,.nat outcome,.nat ticks,.arr xs] := run |
      throw (IO.userError "run format")
    let some rs := xs.mapM row | throw (IO.userError "row format")
    let h::t := rs | throw (IO.userError "empty run")
    let b := Budget.mk steps depth
    unless replay p b outcome ticks rs do throw (IO.userError s!"diverged {name} {steps} {depth}")
    if replay p b outcome ticks ({h with pc := h.pc+1}::t) ||
       replay p b outcome ticks ({h with action := 99}::t) ||
       replay p b outcome (ticks+1) rs || replay p b outcome ticks rs.dropLast then
      throw (IO.userError "accepted an altered observation")
    total := total+rs.length
  IO.println s!"{name} {runs.length} runs {total} positions {4*runs.length} refused edits"

def main (args : List String) : IO Unit := do
  let [folder] := args | throw (IO.userError "expected folder")
  let files ← (System.FilePath.mk folder).readDir
  let names := (files.toList.filterMap fun f =>
    if f.fileName.endsWith ".runs" then some (f.fileName.dropEnd 5).toString else none).mergeSort
  for name in names do inspect folder name
