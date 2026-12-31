import HostTypedExecute

/-! Append a control harness after the original Windows functions. A call
    in the entry task allocates a cell, spawns the selected function and
    gives up the processor. Replay the function's own typed choices while
    the parent is suspended and the global step count is already positive. -/
open Makoto.S1 Schema Cooperative Network Raw.Full
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def codes : Codes Value := ⟨unit,bit true,bit false⟩
private def payload := number 73 .U8
private def response (arg : Nat) : Network.Answer Value := ⟨{},true,arg,payload,unit,fun x _ => x⟩
private def details (m : Meta Value) :=
  (m.id,m.wait,m.wake,m.permit,m.cancelled,m.detached,m.result)

private def reply : Network.Reply Value → Nat × Option Value
  | .data v => (0,some v)
  | .unit => (1,none)
  | .id i => (2,some (number i .Usize))
  | .handle i => (3,i.map (number · .Usize))
  | .locked v => (4,some v)

private def logOf (s : Pool Value) := s.log.map fun (i,r) => (i,reply r)
private def queue (s : Pool Value) := s.rest.map fun t => details t.status

-- Outside the active worker only a join call and returns remain.
private def instruction (x : Stmt) :=
  let op := match x.kind with
    | .Call none (.Fn i) [] [] => some (some i)
    | .Return none => some none
    | _ => none
  (x.site,x.span.file,x.span.lo,x.span.hi,op)

private def frame {C : Type} (cur : Raw.Cursor C) (f : Raw.Frame C) :=
  (f.fid,f.waited,f.unlock,f.stack.map fun
    | .block c => some ((cur.rest c).map instruction)
    | .loop .. => none)

private def stack {C : Type} (cur : Raw.Cursor C) (x : Network.System C Value) (i : Nat) :=
  (x.stack i).map fun q => (q.ticks,frame cur q.live,q.saved.map (frame cur))

private def untouched {C : Type} (cur : Raw.Cursor C) (x y : Network.System C Value) :=
  let s := x.pool
  let t := y.pool
  t.next == s.next && t.newCell == s.newCell && t.locks.isEmpty &&
    (List.range (s.newCell+1)).all (fun i => s.cells i == t.cells i) &&
    (List.range (s.next+1)).all (fun i =>
      i == s.current.id || stack cur y i == stack cur x i)

private inductive Mode where
  | joined | retained | detached | timeout | blocked | race
  deriving BEq, Repr

private def worker (m : Mode) := if m == .race then 3 else 2
private def waits (m : Mode) := m == .joined || m == .race

private def harness (p : Program) (fid : Nat) (mode : Mode) :
    IO (Program × List (Network.Answer Value)) := do
  let some user := p.fns[fid]? | fail "Windows function"
  let some builtin := p.fns[0]? | fail "intrinsic"
  let n := p.fns.length
  let stmt := fun (i : Nat) (op : StmtKind) => Stmt.mk op i ⟨0,i,i+1⟩
  let invoke := fun i => stmt i (.Call none (.Fn (n+i)) [] [])
  let ret := stmt 9 (.Return none)
  let body := fun code => {user with body := some code,ret := .Unit}
  let service := fun (op : Intrinsic) => {builtin with body := none,intrinsic := some op}
  let extra := if mode == .race then [stmt 10 (.Spawn 0 (n+2) [])] else []
  let launch := [invoke 3,invoke 4] ++ extra ++ [stmt 11 (.Spawn 1 fid [])]
  let pause := match mode with
    | .joined | .race => [invoke 5]
    | .detached => [invoke 6,invoke 7]
    | .retained => [invoke 7]
    | .timeout | .blocked => [invoke 8]
  let later := if mode == .retained || mode == .timeout then [invoke 5,ret] else [ret]
  let fs := p.fns ++ [body [invoke 1,ret],body (launch ++ pause ++ later),body [ret],
    service (.Host .SteadyMs),service (.Sync .MutexNew),service (.Sync .TaskJoin),
    service (.Sync .TaskDetach),service (.Sync .TaskYield),service (.Sync .TaskPark)]
  let k := match mode with
    | .timeout => 107
    | .blocked => never
    | _ => worker mode
  let setup := [response 0,response 101] ++ List.replicate (launch.length-1) (response 0) ++
    List.replicate pause.length (response k)
  return ({p with fns := fs,entry := some n},setup)

private def furnished {C : Type} (cur : Raw.Cursor C) (p : Program) (start fid : Nat)
    (mode : Mode) (setup : List (Network.Answer Value)) (seed : Seed) (b : Raw.Budget) :
    IO (Network.System C Value) := do
  let x := Network.run cur p b codes (initial cur p start seed) setup
  let s := x.pool
  let id := worker mode
  let .live := s.stop | fail "harness stopped"
  let some w := x.stack id | fail "worker not spawned"
  let some parent := x.stack 1 | fail "parent absent"
  let some m := s.rest.head? | fail "parent missing from queue"
  let wait := match mode with
    | .race | .joined => Wait.join id
    | .timeout => .park (some 107)
    | .blocked => .park none
    | _ => .ready
  unless s.spent == setup.length && s.spent > 0 && s.now == 101 && s.current.id == id &&
      s.current.detached == (mode == .detached) && s.next == id+1 && s.locks.isEmpty &&
      s.cells 1 == some (some payload) && s.newCell == 2 && w.live.fid == fid &&
      w.saved.isEmpty && w.ticks == 0 && parent.saved.length == 1 &&
      m.status.id == 1 && m.status.wait == wait && (liveOthers s).length == id-1 &&
      (mode != .race || (x.stack 2).isSome) do fail s!"setup {repr mode}/{seed.toNat}"
  return x

private def running {C : Type} (cur : Raw.Cursor C) (x y : Network.System C Value) :=
  let s := x.pool
  let t := y.pool
  untouched cur x y && details t.current == details s.current && queue t == queue s &&
    t.seed == s.seed && t.now == s.now && logOf t == logOf s && (y.stack s.current.id).isSome

private def finishWorker {C : Type} (cur : Raw.Cursor C) (p : Program)
    (mode : Mode) (seed : Seed) (b : Raw.Budget) (x y : Network.System C Value)
    (v : Value) : IO Unit := do
  let id := worker mode
  let t := y.pool
  let tag := s!"{p.package}/{repr mode}/{seed.toNat}"
  let delayed := mode == .race && seed == 1
  let expectedSeed := if mode == .race then (draw x.pool.seed).1 else x.pool.seed
  let late := mode == .retained || mode == .timeout
  let stored := late || mode == .blocked
  let wake := fun val => (1,reply (.data val))::logOf x.pool
  let expectedLog := if waits mode && !delayed then wake v
    else if mode == .timeout then wake codes.timeout else logOf x.pool
  unless untouched cur x y && (y.stack id).isNone && t.spent == b.steps &&
      t.seed == expectedSeed && t.now == (if mode == .timeout then 107 else 101) &&
      logOf t == expectedLog do fail s!"{tag} exit changed stack, clock or log"
  let done := t.rest.find? fun h => h.status.id == id
  if stored then
    unless (done.bind fun h => h.status.result) == some v do fail s!"{tag} lost result"
  else if done.isSome then fail s!"{tag} result retained"
  if mode == .blocked then
    let .deadlock := t.stop | fail s!"{tag} parked forever"
    unless (t.rest.map fun h => h.status.id) == [1,id] do fail s!"{tag} lost parked task"
    return
  let .live := t.stop | fail s!"{tag} finished scheduler"
  let more := {b with steps := b.steps+3}
  let mut z := y
  if mode == .race then
    let [r] := t.rest | fail s!"{tag} wrong queue"
    if delayed then
      unless t.current.id == 2 && r.status.id == 1 && r.status.wait == .ready &&
          r.status.wake == some v do fail s!"{tag} pending wake"
      z := tick cur p more codes y (Typed.encode unit {})
    else
      unless r.status.id == 2 && r.status.wait == .ready && r.status.result.isNone do
        fail s!"{tag} lost runnable peer"
  else if t.rest.length != stored.toNat then fail s!"{tag} wrong number retained"
  if late then
    unless t.current.id == 1 do fail s!"{tag} missing later joiner"
    z := tick cur p more codes y (response id)
    unless z.pool.rest.isEmpty && logOf z.pool == (1,reply (.data v))::logOf t do
      fail s!"{tag} join did not consume stored result"
  let .live := z.pool.stop | fail s!"{tag} resume"
  unless z.pool.current.id == 1 && z.pool.current.wait == .ready && z.pool.current.wake.isNone &&
      (!waits mode || logOf z.pool == wake v) do fail s!"{tag} wrong parent wake"
  let endState := Network.run cur p more codes z [Typed.encode unit {},Typed.encode unit {}]
  let .returned value := endState.pool.stop | fail s!"{tag} parent failed to return"
  unless value == unit && (endState.stack 1).isNone do fail s!"{tag} parent exit"

private def replay {C : Type} (cur : Raw.Cursor C) (p : Program) (start fid : Nat)
    (mode : Mode) (setup : List (Network.Answer Value)) (seed : Seed) (out : Calls.Good) :
    IO Unit := do
  let relative : Raw.Budget := ⟨out.state.ticks,32⟩
  let budget := {relative with steps := setup.length + relative.steps}
  let x ← furnished cur p start fid mode setup seed budget
  let tag := s!"{p.package}/{repr mode}/{seed.toNat}"
  let id := worker mode
  let answers := Typed.supply unit out.value out.choices
  let mut y := x
  let some q := Raw.beginAt cur p fid | fail s!"{tag} no typed body"
  let mut localState := q
  for a in answers.dropLast do
    let .live := y.pool.stop | fail s!"{tag} premature stop"
    let some active := y.stack id | fail s!"{tag} missing worker"
    let .ordinary := command cur p active | fail s!"{tag} nonlocal command"
    let event := Raw.step cur p relative a.localStep localState
    unless a.value == unit && !a.localStep.moreTasks && (advise y.pool a .ordinary).moreTasks &&
        event.status == .running do fail s!"{tag} nonlocal advice"
    localState := event.state
    y := tick cur p budget codes y a
    let some now := y.stack id | fail s!"{tag} early exit"
    unless running cur x y && y.pool.spent == x.pool.spent+localState.ticks &&
        now.ticks == y.pool.spent && now.live.fid == localState.live.fid &&
        now.saved.map Raw.Frame.fid == localState.saved.map Raw.Frame.fid do
      fail s!"{tag} shifted prefix"
  let some last := answers.getLast? | fail s!"{tag} no return"
  let stop := Raw.step cur p relative last.localStep localState
  unless stop.status == .returned && stop.state.ticks == relative.steps &&
      last.value == out.value && y.pool.spent+1 == budget.steps do fail s!"{tag} final step"
  let result := Network.run cur p budget codes x answers
  finishWorker cur p mode seed budget x result out.value
  let fake := if out.value == unit then bit true else unit
  let edited := answers.dropLast ++ [{last with value := fake}]
  finishWorker cur p mode seed budget x (Network.run cur p budget codes x edited) fake
  let cut := Network.run cur p {budget with steps := budget.steps-1} codes x answers
  let .fault .steps := cut.pool.stop | fail s!"{tag} missing step fault"
  unless running cur x cut && cut.pool.spent == budget.steps do fail s!"{tag} consumed worker"

private def sameAdvice (a : Raw.Advice) :=
  (a.condition,a.arm,a.valid,a.failed,a.moreTasks,a.switches,a.folded)

private def sameAnswer (a : Network.Answer Value) :=
  (sameAdvice a.localStep,a.arg,a.value,a.allocation,a.replacement)

private def checkTyped (p : Program) (fid : Nat) (input : Calls.Oracle) (out : Calls.Good) :
    IO Unit := do
  let b : Raw.Budget := ⟨out.state.ticks,32⟩
  let n := out.choices.length
  let short := {b with steps := b.steps-1}
  let .success actual := Calls.enter p fid [] b n input | fail "exact relative budget"
  let some t := Typed.execute p fid [] b n input codes 0 | fail "typed scheduler"
  let .returned v := t.state.pool.stop | fail "typed return"
  let supplied := Typed.supply unit out.value out.choices
  unless v == out.value && actual.value == v && t.state.pool.spent == b.steps &&
      actual.state.ticks == b.steps && actual.choices.map sameAdvice == out.choices.map sameAdvice &&
      t.answers.map sameAnswer == supplied.map sameAnswer do fail "changed typed execution"
  let .rejected .limit _ count := Calls.enter p fid [] short n input | fail "relative step cut"
  let .rejected .limit _ _ := Calls.enter p fid [] b (n-1) input | fail "relative fuel cut"
  unless count == b.steps && (Typed.execute p fid [] short n input codes 0).isNone &&
      (Typed.execute p fid [] b (n-1) input codes 0).isNone do fail "scheduler accepted cut"

def main (args : List String) : IO Unit := do
  let root::_ := args | fail "provide Windows Core directory"
  let examples := [("pair",6,number 248 .U8),("octet",6,number 77 .U8),
    ("mask",5,number 0 .U8),("codec",7,unit),("search",8,unit),
    ("divrem",6,unit),("workspace",7,number 36 .U8)]
  let mut runs := 0
  let mut answers := 0
  for (name,fid,expected) in examples do
    let bs := (← IO.FS.readBinFile (System.FilePath.mk root / (name ++ ".json"))).data.toList
    let some original := Raw.decode bs | fail s!"decode {name}"
    let input : Calls.Oracle := if name == "pair" then
      fun i => some (if i == 0 then 1 else 9) else Calls.noInput
    let .success out := Calls.enter original fid [] ⟨512,32⟩ 4096 input | fail s!"typed {name}"
    unless original.package == name && out.value == expected do fail s!"source result {name}"
    checkTyped original fid input out
    for mode in [Mode.joined,.retained,.detached,.timeout,.blocked,.race] do
      let (p,setup) ← harness original fid mode
      checkTyped p fid input out
      -- Both seeds dispatch the worker first. In the race, seed 0
      -- resumes the joiner immediately and seed 1 first runs its peer.
      for seed in [0,1] do
        replay Raw.machine p original.fns.length fid mode setup seed out
        replay Raw.source p original.fns.length fid mode setup seed out
        runs := runs+2
        answers := answers+2*out.choices.length
  IO.println s!"{runs} worker exits across {examples.length} Windows functions, {answers} answers."
  IO.println s!"{runs} changed return payloads and {runs} one-step-short global budgets."
