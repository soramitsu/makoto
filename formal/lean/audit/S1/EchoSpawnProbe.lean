import EchoSpawnStart

open Makoto.S1 EchoSpawn EchoShared SharedCells HostSpawn Tasks HostLive
set_option autoImplicit false
set_option maxRecDepth 8192

private def reject {α : Type} (s : String) : IO α := throw (IO.userError s)

private def sample (x y : Int) (i : Nat) : Snapshot :=
  let m := mutexHandle i
  let a := counter (i+1) 8
  let s : LocalFrame := fun
    | 21 => some (Value.num .u64 y)
    | 27 => some (Value.num .i64 x)
    | 29 => some (Value.num .u64 41)
    | _ => none
  ⟨install s m a,bundle (parent m a) [(2,7)]⟩

private def sameSlots (s t : LocalFrame) : Bool :=
  (List.range 50).all fun i => samePayload (s i) (t i)

private def altered (q : Snapshot) (i : Nat) (v : Option Value) : Snapshot :=
  {q with slots := setSlot q.slots i v}

private def activate (p : Schema.Program) (task : Snapshot) (x y : Int) : IO Unit := do
  let some f := p.fns[14]? | reject "closure"
  let some [⟨.Call none (.Fn 7) args [],0,_⟩,_] := f.body | reject "closure call"
  let some (into,saved) := Closure.relay task.slots args | reject "closure transfer"
  unless sameSlots into task.slots && sameSlots saved (EchoClosure.residue x y) &&
      (Closure.relay saved args).isNone do reject "closure reused an argument"
  let some c := Raw.beginAt Raw.machine p 14 | reject "closure entry"
  let ⟨.call,.running,⟨service,[suspended],1⟩⟩ := Raw.step Raw.machine p ⟨1,2⟩ {} c |
    reject "missing service call"
  unless service.fid == 7 && suspended.fid == 14 do reject "wrong call stack"
  let .abort .depth := (Raw.step Raw.machine p ⟨1,1⟩ {} c).status | reject "shallow call"

private def advance (p : Schema.Program) (switches : Bool) : IO Unit := do
  let some f := p.fns[10]? | reject "main"
  let some code := f.body | reject "main body"
  let some loop := code[21]? | reject "loop"
  let .While _ _ _ _ body _ := loop.kind | reject "loop body"
  let c := EchoSpawn.caller body [] [] 14 11
  let e := Raw.step Raw.machine p ⟨12,1⟩ {switches} c
  unless e.mark == (if switches then .yield else .next) &&
      e.status == (if switches then .switched else .running) && e.state.ticks == 12 do
    reject "wrong caller control"
  let [.block w] := e.state.live.stack | reject "lost continuation"
  let some (⟨.Switch (.Move 35) _,55,_⟩,_) := Raw.machine.fetch w |
    reject "wrong task consumer"
  let .abort .steps := (Raw.step Raw.machine p ⟨11,1⟩ {switches} c).status |
    reject "exhausted caller steps"

private def exercise (p : Schema.Program) (socket limit : Int) (i : Nat) : IO Nat := do
  let q := sample socket limit i
  let some a := prepare p q 8 | reject "spawn refused"
  let req := request q a
  unless req.dst == 35 && req.tag == 14 && a.socket == socket && a.limit == limit &&
      a.mutexId == i && a.counterId == i+1 && a.counterTag == 8 do reject "incorrect launch"
  let some (n,vs,s) := cloneArgs q.slots (fun _ => false) i | reject "clone moves"
  unless n == i && sameSlots s req.residual &&
      sameFields vs (values a.mu a.count socket limit) do reject "changed operands"
  let .spawn tag childFrame k := (issue q req : Action Snapshot Unit Unit) | reject "no request"
  let pool : Tasks.Pool Snapshot Unit :=
    ⟨(Table.empty.push (.live 10 q)).push (.done 7 ()),
      ⟨i+2,fun k => if k = i then some ⟨.mutex,2,()⟩
        else if k = i+1 then some ⟨.atomic,8,()⟩ else none⟩⟩
  let no := pool.resume mainId 10 (k none)
  let yes := Rights.fork pool mainId 10 (k (some pool.tasks.next)) tag childFrame
  let some (.live 10 refused) := no.tasks.read mainId | reject "missing refusal"
  let some (.live 10 granted) := yes.tasks.read mainId | reject "missing result"
  let some (.live 14 childTask) := yes.tasks.read pool.tasks.next | reject "missing child"
  unless no.tasks.next == 3 && (no.tasks.read 3).isNone &&
      yes.tasks.next == 4 && childTask.grants.workers.isEmpty &&
      sameSlots childTask.slots (child a.mu a.count socket limit) &&
      refused.grants.workers == [(2,7)] && granted.grants.workers == [(3,14),(2,7)] &&
      sameSlots refused.slots (setSlot q.slots 35 (some (.optional none))) &&
      sameSlots granted.slots (setSlot q.slots 35 (some (.optional (some (.task 3))))) do
    reject "parent, worker or ownership mismatch"
  activate p childTask socket limit
  let [m,c] := childTask.grants.cells | reject "missing cell permission"
  unless HostSpawn.same m a.mu && HostSpawn.same c a.count do reject "wrong cells"
  let some (vs',t) := forward childTask.slots | reject "closure operands"
  unless sameFields vs vs' && (t 1).isNone && (t 2).isNone && (forward t).isNone do
    reject "closure handoff"
  let some (got,u) := operand granted.slots (.move 35) | reject "task move"
  unless got.same (.optional (some (.task 3))) && sameSlots u q.slots &&
      (operand granted.slots (.copy 35)).isNone && (dropPlace granted.slots ⟨35,[]⟩).isNone &&
      (operand u (.move 35)).isNone do reject "task reused"
  let missing := [12,17,21,27].map fun j => altered q j none
  let occupied := [31,32,33,34,35].map fun j => altered q j (some (.task 9))
  let wrong := [
    altered q 12 (some (wrapped a.count)),
    altered q 17 (some (wrapped a.mu)),
    altered q 27 (some (.num .i64 (-9223372036854775809))),
    altered q 27 (some (.num .i64 9223372036854775808)),
    altered q 21 (some (.num .u64 (-1))),
    altered q 21 (some (.num .u64 18446744073709551616)),
    {q with grants := {cells := [a.mu]}},
    {q with grants := {cells := [a.count]}},
    sample socket limit 0,
    {q with
      slots := setSlot q.slots 17 (some (wrapped (counter i 8)))
      grants := {cells := [a.mu,counter i 8]}}]
  let bad := missing ++ occupied ++ wrong
  for z in bad do
    if (prepare p z 8).isSome then reject "malformed input accepted"
  if (prepare p q 9).isSome then reject "wrong counter tag accepted"
  return bad.length+1

private def changed (p : Schema.Program) : IO Nat := do
  let some f := p.fns[10]? | reject "entry"
  let some code := f.body | reject "entry body"
  let some loop := code[21]? | reject "accept loop"
  let .While h test inv dec body flag := loop.kind | reject "loop"
  let some spawn := body[14]? | reject "spawn"
  let some workerFn := p.fns[14]? | reject "worker"
  let some dst := f.locals[35]? | reject "task local"
  let replace := fun i (fn : Schema.Func) => {p with fns := p.fns.set i fn}
  let put := fun j (s : Schema.Stmt) =>
    let block := body.set j s
    let stmts := code.set 21 {loop with kind := .While h test inv dec block flag}
    replace 10 {f with body := some stmts}
  let edit := fun (k : Schema.StmtKind) => put 14 {spawn with kind := k}
  let tests := [
    {p with entry := some 14},
    replace 10 {f with locals := f.locals.set 35 {dst with ghost := true}},
    replace 10 {f with locals := f.locals.set 35 {dst with ty := .Task .Unit}},
    replace 10 {f with effects := [.Alloc]},
    replace 14 {workerFn with body := none},
    replace 14 {workerFn with effects := []},
    edit (.Spawn 35 7 [.Copy 27,.Move 32,.Move 34,.Copy 21]),
    edit (.Spawn 36 14 [.Copy 27,.Move 32,.Move 34,.Copy 21]),
    edit (.Spawn 35 14 [.Copy 27,.Move 34,.Move 32,.Copy 21]),
    edit (.Spawn 35 14 [.Copy 27,.Move 32,.Move 32,.Copy 21]),
    edit (.Spawn 35 14 [.Copy 27,.Copy 32,.Move 34,.Copy 21]),
    edit (.Spawn 35 14 [.Copy 27,.Move 32,.Copy 34,.Copy 21]),
    edit (.Spawn 35 14 [.Copy 27,.Move 12,.Move 17,.Copy 21]),
    edit (.Spawn 35 14 [.Copy 27,.Move 32,.Move 34]),
    edit (.Spawn 35 14 [.Copy 21,.Move 32,.Move 34,.Copy 27])]
  for bad in tests do
    if (prepare bad (sample 1 2 1) 8).isSome then reject "changed declaration or spawn"
  for j in [10:15] do
    let some stmt := body[j]? | reject "launch site"
    if (prepare (put j {stmt with site := stmt.site+1}) (sample 1 2 1) 8).isSome then
      reject "changed launch site"
  return tests.length+5

def main (paths : List String) : IO Unit := do
  let [path] := paths | reject "expected echo.json"
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some p := EchoLock.decode bytes | reject "noncanonical Echo Core"
  unless EchoShared.check p && EchoClosure.check p do reject "wrong Echo code"
  advance p false
  advance p true
  let edits ← changed p
  let mut bad := 0
  let mut cases := 0
  for (socket,limit) in [(-9223372036854775808,0),(0,1),(9223372036854775807,18446744073709551615)] do
    for i in [1,42] do
      bad := bad + (← exercise p socket limit i)
      cases := cases+1
  unless cases == 6 && bad == 120 && edits == 20 do reject "coverage"
  IO.println "Echo spawn resumes at site 55 with both switch decisions and enters service 7 from closure 14"
  IO.println s!"Echo spawn at 10/54, {cases} launches and {cases} refusals, {bad} input and {edits} Core mutations refused"
