import HostEchoLockStep
import HostReadyInputs

/-! Reach the lock by chosen control advice from the real worker closure.
    The concrete store at the lock is supplied separately. Replay the
    complete data callback, publication and unlock with that store. -/
open Makoto.S1 Schema Raw Full EchoLock HostLive.EchoLockStep
open HostLive.Samples (failCase)
set_option autoImplicit false
set_option maxRecDepth 6144

private def arrive (p : Schema.Program) : IO EchoLock.Cursor := do
  let some start := Raw.beginAt machine p 14 | failCase "worker entry"
  let mut c := start
  for _ in [:100] do
    let mut take := false
    match c.live.stack with
    | .loop l .head _ :: _ => take := l.site == 3
    | .block w :: _ =>
      if let some (stmt,_) := machine.fetch w then
        if c.live.fid == 7 && stmt.site == 47 then
          unless w.pc == 16 && c.saved.map (·.fid) == [14] do failCase "lock position"
          return c
    | _ => pure ()
    let e := Raw.step machine p ⟨256,4⟩ {condition := take} c
    unless e.status == .running do failCase "unexpected branch"
    c := e.state
  failCase "lock was not reached"

private def store (f : Func) (got put : Int) : Store :=
  let values := [number 9 .I64,unit,unit,number 4 .U64] ++ List.replicate (f.locals.length-4) empty
  ⟨(values.set 16 (number got .U64)).set 17 (number put .U64),[],[]⟩

private def test (p : Schema.Program) (f : Func) (c : EchoLock.Cursor) (x : Point)
    (stmt : Stmt) (next : Window) (r a got put : Int) : IO Unit := do
  let s := store f got put
  unless ready p f s do failCase "typed snapshot"
  let frame := worker 4 5 8 s
  let some q := capture p stmt frame | failCase "worker capture"
  unless q.id == 4 && q.got == number got .U64 && q.put == number put .U64 do failCase "loan values"
  let some (vs,looks,[],after) := Calls.lend p (fun _ => false) s 1 [⟨1,.Ref⟩,⟨2,.Ref⟩]
    [.Shared ⟨16,[]⟩,.Shared ⟨17,[]⟩] | failCase "loan setup"
  unless vs == [q.got,q.put] && looks.map (·.1) == [1,2] && after.locals == s.locals do
    failCase "loan changed caller"
  let b : Budget := ⟨26,2⟩
  let up := suspended c next x.tail
  let total := Context.budget up b
  let old := stats r a
  let want := Record.recValue r a got put
  let .success out := Calls.enter p 13 (arguments q old) b 26 | failCase "callback"
  let run := EchoLock.run p b 26 q old
  let .ok (v,res) := run | failCase "lock run"
  unless statsValue old && statsValue v && v == want && res == unit && out.value == unit &&
      out.memory.live.store.locals == [v,q.got,q.put] do failCase "wrong update"
  let pool : EchoLock.Pool := ⟨⟨3,fun i => if i == 2 then some (.live 15 (.pop frame .next .root)) else none⟩,
    ⟨6,fun i => if i == 4 then some ⟨.mutex,2,old⟩ else if i == 5 then
      some ⟨.atomic,8,number 4 .U64⟩ else none⟩⟩
  let .running post := commit pool 2 15 frame .root 4 run | failCase "callback fault"
  let some ⟨.mutex,2,published⟩ := post.cells.read 4 | failCase "publication"
  let some ⟨.atomic,8,other⟩ := post.cells.read 5 | failCase "counter disappeared"
  let some (.live 15 (.pop resumed .next .root)) := post.tasks.read 2 | failCase "worker lost"
  unless published == want && other == number 4 .U64 && resumed.mutex 1 == some 4 &&
      resumed.store.locals == s.locals do failCase "post-state"
  let paused := Raw.step machine p total {moreTasks := true} c
  let enter := Raw.step machine p total {moreTasks := true} paused.state
  unless paused.mark == .wait && paused.status == .switched && paused.state.ticks == c.ticks &&
      enter.mark == .call && enter.state.live.fid == 13 && enter.state.live.unlock do failCase "lock entry"
  let last :: rest := out.choices.reverse | failCase "missing final step"
  let (.running,final) := Raw.run machine p total enter.state rest.reverse | failCase "control trace"
  let unlock := Raw.step machine p total last final
  let .block w :: .loop l .body false :: .block tail :: [] := unlock.state.live.stack
    | failCase "worker loop frame"
  unless unlock.mark == .ret && unlock.status == .switched && unlock.state.live.fid == 7 &&
      unlock.state.saved.map (·.fid) == [14] && unlock.state.ticks == c.ticks + 1 + out.state.ticks &&
      w.pc == 17 && tail.pc == 4 && l.site == 3 do failCase "wrong lock exit"

private def refusals (p : Schema.Program) (f : Func) (stmt : Stmt) : IO Unit := do
  let s := store f 1 2
  for (i,v) in [(16,empty),(17,empty),(16,number 1 .I64),(17,number (-1) .U64)] do
    let t := {s with locals := s.locals.set i v}
    if ready p f t || (capture p stmt (worker 4 5 8 t)).isSome then failCase "bad loan"
  if (capture p stmt (worker 0 5 8 s)).isSome then failCase "zero cell"
  let wrong := EchoShared.frame (EchoShared.worker (EchoShared.counter 5 8) (EchoShared.mutexHandle 4)) s
  if (capture p stmt wrong).isSome then failCase "wrong handle"
  let .WithLock d q j args := stmt.kind | failCase "lock site"
  let swapped := {stmt with kind := .WithLock d q j args.reverse}
  if (capture p swapped (worker 4 5 8 s)).isSome then failCase "reordered loans"
  for (b,n) in [(Budget.mk 26 1,26),(⟨0,2⟩,26),(⟨26,2⟩,1)] do
    let .rejected .limit .. := Calls.enter p 13 [stats 1 1,number 1 .U64,number 2 .U64] b n
      | failCase "callback limit"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected echo.json"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := EchoLock.decode bs | failCase "Core"
  let some f := p.fns[7]? | failCase "handler"
  let some x := position f | failCase "loop"
  let some (stmt,next) := machine.fetch x.cur | failCase "lock"
  unless verifyBytes bs && !verifyBytes (bs ++ [0]) do failCase "byte check"
  let c ← arrive p
  let top : Int := 18446744073709551615
  for (r,a) in [(0,0),(20,10),(top-2,top-2),(top,top)] do
    for (got,put) in [(0,4),(2,0),(5,5),(top,top)] do test p f c x stmt next r a got put
  refusals p f stmt
  IO.println "Echo lock, 16 typed captures, publications and loop resumptions, 11 refusals"
