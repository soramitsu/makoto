import HostFuelBound

/-! Check all live prefixes on both cursors, replay the complete answer
    stream from entry and test a different suffix on each stopped state.
    Edits to decoded Echo isolate scheduler and control transitions. -/
open Makoto.S1 Schema Cooperative Network
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 512

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def codes : Codes Nat := ⟨0,1,2⟩
private def stmt (i : Nat) (kind : StmtKind) : Stmt := ⟨kind,i,⟨0,i,i+1⟩⟩
private def callAt (i : Nat) := stmt (100+i) (.Call none (.Fn i) [] [])
private def ret := stmt 90 (.Return none)
private def spawnChild := stmt 91 (.Spawn 0 14 [])
private def lock := stmt 92 (.WithLock none ⟨0,[]⟩ 15 [])
private def loopAt (site : Nat) (body : Raw.Block) (head : Raw.Block := []) :=
  stmt site (.While head (.Copy 0) [] [] body false)
private def branch (i : Nat) (body : Raw.Block) := stmt i (.If (.Copy 0) body [])
private def nested : Nat → Raw.Block
  | 0 => []
  | i+1 => [branch i (nested i)]

private inductive End where
  | live | returned (n : Nat) | fault (why : Raw.Trap) | invalid | deadlock
  deriving BEq, Repr

private def outcome : Terminal Nat → End
  | .live => .live
  | .returned n => .returned n
  | .fault why => .fault why
  | .invalid => .invalid
  | .deadlock => .deadlock

private structure Trial where
  name : String
  program : Program
  condition : Bool := true
  grant : Bool := true
  expect : End := .returned 7

private def trials (p : Program) : IO (List Trial) := do
  let some parent := p.fns[10]? | fail "Echo listener"
  let some worker := p.fns[14]? | fail "Echo worker"
  let some builtin := p.fns[0]? | fail "intrinsic"
  let mut fs := p.fns
  for (op,i) in [SyncOp.MutexNew,.TaskYield,.TaskJoin,.TaskPark,.TaskUnpark].zipIdx do
    fs := fs.set i {builtin with body := none,intrinsic := some (.Sync op)}
  let edit := fun (body work inner : Raw.Block) =>
    let a := fs.set 10 {parent with body := some body}
    let b := a.set 14 {worker with body := some work}
    {p with fns := b.set 15 {worker with body := some inner}}
  let only := fun body => edit body [ret] [ret]
  let child := edit [spawnChild,branch 3 [callAt 2],ret] [callAt 1,ret] [ret]
  let locked := edit [callAt 0,spawnChild,lock,callAt 2,ret] [lock,ret] (nested 3 ++ [ret])
  let waking := edit [spawnChild,callAt 3,callAt 2,ret] [callAt 4,ret] [ret]
  return [
    {name := "echo-yes",program := p},
    {name := "echo-no",program := p,condition := false,grant := false,expect := .fault .steps},
    {name := "empty",program := only [],expect := .fault .missingReturn},
    {name := "repeat",program := only [loopAt 4 [],ret],expect := .fault .steps},
    {name := "skip",program := only [loopAt 5 [],ret],condition := false},
    {name := "nested",program := only (nested 12 ++ [ret])},
    {name := "break",program := only [loopAt 7 [loopAt 8 [stmt 9 (.Break 1)]] (nested 4),ret]},
    {name := "continue",program := only [loopAt 7 [loopAt 8 [stmt 9 (.Continue 1)]],ret],
      expect := .fault .steps},
    {name := "grant",program := child},
    {name := "refusal",program := child,condition := false,grant := false},
    {name := "locks",program := locked},
    {name := "wake",program := waking},
    {name := "park",program := only [callAt 3,ret],expect := .deadlock},
    {name := "absent",program := only [lock,ret],expect := .invalid},
    {name := "call",program := edit [callAt 15,ret] [ret] (nested 4 ++ [ret])},
    {name := "depth",program := edit [callAt 15,ret] [ret] [callAt 15,ret],
      expect := .fault .depth}]

private def input (t : Trial) (op : Network.Op) : Network.Answer Nat :=
  let arg := match op with
    | .sync .TaskJoin => 2
    | .sync .TaskPark => never
    | _ => 1
  ⟨{condition := t.condition},t.grant,arg,7,8,Nat.add⟩

private def status (m : Meta Nat) :=
  (m.id,m.wait,m.wake,m.permit,m.cancelled,m.detached,m.result)

private def reply : Reply Nat → Nat × Option Nat
  | .data n => (0,some n)
  | .id n => (1,some n)
  | .locked n => (2,some n)
  | .handle task => (3,task)
  | .unit => (4,none)

private def frame {C : Type} (cur : Raw.Cursor C) (f : Raw.Frame C) :=
  (f.fid,f.waited,f.unlock,f.stack.map fun
    | .block c => ((cur.rest c).map Stmt.site,none)
    | .loop l phase first => ([l.site],some (phase,first)))

private def snapshot {C : Type} (cur : Raw.Cursor C) (x : Network.System C Nat) :=
  let s := x.pool
  let stacks := (List.range (s.next+1)).map fun i =>
    (x.stack i).map fun q => (q.ticks,frame cur q.live,q.saved.map (frame cur))
  (outcome s.stop,s.spent,status s.current,s.rest.map (fun t => status t.status),
    s.seed,s.now,s.next,s.newCell,(List.range (s.newCell+1)).map s.cells,s.locks,
    s.log.map (fun (id,r) => (id,reply r)),stacks)

private structure Report where
  turns : List (Nat × Nat × Nat × Raw.Mark × Raw.Status) := []
  unpaid : Nat := 0
  waits : Nat := 0
  over : Nat := 0
  deriving BEq

private def exercise {C : Type} (cur : Raw.Cursor C) (t : Trial) (seed : Seed)
    (b : Raw.Budget) : IO Report := do
  let p := t.program
  let bound := 8*b.steps+3
  let start : Network.System C Nat := Network.initial cur p 10 seed
  let mut x := start
  let mut data := []
  let mut result : Report := {}
  let tag := s!"{t.name}/{seed.toNat}/{b.steps}"
  for k in [:bound] do
    let s := x.pool
    let .live := s.stop | fail s!"{tag} expected live"
    unless s.spent ≤ b.steps && s.next ≤ s.spent+2 && Registry.Fuel.mass x.stack (s.next+1) + k ≤ 8*s.spent+2 do
      fail s!"{tag} prefix {k}, charged {s.spent}"
    let some q := x.stack s.current.id | fail s!"{tag} missing stack"
    let a := input t (command cur p q)
    let e := Registry.Simulation.event cur p b s a q
    let next := tick cur p b codes x a
    unless next.pool.spent == e.state.ticks && s.spent ≤ next.pool.spent && next.pool.spent ≤ s.spent+1 do
      fail s!"{tag} charge {k}"
    let unpaid := next.pool.spent == s.spent
    if e.mark == .wait then
      unless unpaid && !(liveOthers s).isEmpty && !q.live.waited && e.state.live.waited do
        fail s!"{tag} lock switch"
    data := a::data
    result := {
      turns := (s.spent,s.current.id,s.next,e.mark,e.status)::result.turns,
      unpaid := result.unpaid + unpaid.toNat,waits := result.waits + (e.mark == .wait).toNat,
      over := result.over + (decide (s.spent < k)).toNat}
    x := next
    if outcome x.pool.stop != .live then break
  let stop := outcome x.pool.stop
  if stop == .live then fail s!"{tag} live after {bound} answers"
  if b.steps == 64 then
    unless stop == t.expect do fail s!"{tag} got {repr stop}, expected {repr t.expect}"
  if b.steps == 2 then
    match t.name with
    | "repeat" =>
      unless result.turns.length == 7 && result.unpaid == 4 && result.over == 4 &&
          result.turns.head?.map Prod.fst == some 2 do fail s!"{tag} six live answers for two steps"
    | "locks" =>
      unless result.waits > 0 && result.over > 0 && (result.turns.reverse[2]?).any
          (fun (spent,_,next,mark,_) => spent == 2 && next == 3 && mark == .wait) do
        fail s!"{tag} no pre-lock wait with live worker"
    | _ => pure ()
  if t.name == "nested" && b.steps == 12 then
    unless data.length == 25 && result.unpaid == 12 do fail "nested arm pops"
  let poison : Network.Answer Nat := ⟨{failed := true,condition := !t.condition},false,99,42,0,Nat.mul⟩
  let full := data.reverse ++ List.replicate (bound - data.length) poison
  let replay := Network.run cur p b codes start full
  let later := Network.run cur p b codes replay [poison,input t .ordinary,poison]
  unless full.length == bound && snapshot cur replay == snapshot cur x &&
    snapshot cur later == snapshot cur x do fail s!"{tag} stopped state changed"
  if stop != .fault .steps then
    let spent := replay.pool.spent
    let exactRun := Network.run cur p {b with steps := spent} codes start full
    unless spent ≤ b.steps && snapshot cur exactRun == snapshot cur replay do
      fail s!"{tag} exact charge changed the final state"
    if 0 < spent then
      let short := Network.run cur p {b with steps := spent-1} codes start full
      unless outcome short.pool.stop == .fault .steps && short.pool.spent == spent do
        fail s!"{tag} one step short at {spent}"
  return result

def main (args : List String) : IO Unit := do
  let [file] := args.filter (·.endsWith "echo.json") | fail "expected echo.json"
  let some p := Registry.check (← IO.FS.readBinFile file).data.toList 64 10 | fail "Echo Core"
  let mut count := 0
  let mut prefixes := 0
  let mut unpaid := 0
  let mut waits := 0
  let mut over := 0
  for t in ← trials p do
    unless Registry.checks t.program 64 do fail s!"scan {t.name}"
    for n in [0,1,2,3,4,5,6,8,12,16,24,32,64] do
      for k in [0,1,17,65535] do
        let seed := BitVec.ofNat 64 k
        let a ← exercise Raw.source t seed ⟨n,8⟩
        let b ← exercise Raw.machine t seed ⟨n,8⟩
        unless a == b do fail s!"cursor mismatch {t.name}/{k}/{n}"
        count := count + 2
        prefixes := prefixes + 2*a.turns.length
        unpaid := unpaid + 2*a.unpaid
        waits := waits + 2*a.waits
        over := over + 2*a.over
  IO.println s!"{count} stable terminal runs, {prefixes} live prefixes, {unpaid} unpaid ticks, {waits} lock waits, {over} live prefixes longer than spent."
