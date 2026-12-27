import EchoExitLock

/-! Test acquisition, the post-lock condition, both loop decisions,
    the actual close site and the wake and no-wake return paths. -/
open Makoto.S1 Schema Raw Full Goal HostLive
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)
private def obs : Machine.Obs := fun _ _ => []
private def tape (status : Int) : Machine.Tape obs := fun i a =>
  let r : Host.Reply := ⟨if i == 0 then status else -2,[]⟩
  if ok : Host.Admitted obs a.call a.initial r then ⟨r,ok⟩ else Host.fallback obs a.call a.initial

private def trial (p : Schema.Program) (f : Func) (x : EchoLockStep.Point) (nested stop : Bool)
    (rounds : Nat) (parent status : Int) : IO Unit := do
  let some wrapper := p.fns[14]? | failCase "missing caller"
  let some wrapCode := wrapper.body | failCase "caller body"
  let stack : List (Raw.Frame Window) := if nested then
    [⟨14,[.block ⟨wrapCode,1⟩],false,false⟩] else []
  let z : Raw.Config Window := ⟨⟨7,x.atLock,false,false⟩,stack,73⟩
  let locals := (List.replicate f.locals.length Full.empty).set 0 (number 17 .I64)
  let locals := (locals.set 3 (number parent .U64)).set 6 (number rounds .U64)
  let locals := ((locals.set 16 (number 3 .U64)).set 17 (number 4 .U64)).set 18 (Full.bit stop)
  let s : Store := ⟨locals,[],[⟨4,[],20,4096,0⟩]⟩
  unless Full.typed p f s && EchoLockStep.ready p f s do failCase "active worker locals"
  let some (lock,next) := machine.fetch x.cur | failCase "lock"
  let some q := EchoLock.capture p lock (EchoLockStep.worker 10 20 30 s) | failCase "capture"
  let .success o := Calls.enter p 13 (EchoLock.arguments q (EchoLock.stats 20 17)) ⟨26,2⟩ 26
    | failCase "callback"
  unless o.memory.live.store.locals[0]? == some (EchoLock.stats 23 21) do failCase "accounting"
  let some last := o.choices.getLast? | failCase "callback decisions"
  let (.running,before) := Raw.run machine p ⟨200,5⟩ z ({} :: o.choices.dropLast)
    | failCase "callback control"
  let ⟨.ret,.switched,resumed⟩ := Raw.step machine p ⟨200,5⟩ last before | failCase "unlock"
  let .block pos :: _ := resumed.live.stack | failCase "resumed worker"
  unless resumed.live.fid == 7 && pos.pc == next.pc && pos.pc == 17 &&
      resumed.ticks == 74 + o.state.ticks do failCase "wrong continuation"
  let some (branch,_) := machine.fetch next | failCase "stop test"
  let m : Calls.State := ⟨⟨7,s,[],[],none⟩,Calls.noInput,[],2⟩
  let ctx : Machine.Memory obs := ⟨m,Effects.World.finite [some 17],tape status⟩
  let .ok test := Machine.perform p ctx branch.kind | failCase "worker test"
  unless test.advice.condition == stop do failCase "stop mismatch"
  let mut ctx := test.data
  if stop then
    let .If _ [leave] [] := branch.kind | failCase "stop block"
    let .ok endLoop := Machine.perform p ctx leave.kind | failCase "stop instruction"
    ctx := endLoop.data
  else
    let [head] := x.loop.head | failCase "loop header"
    let .ok read := Machine.perform p ctx head.kind | failCase "round count"
    let .ok guardStep := (Machine.engine obs).branch read.data x.loop.cond | failCase "loop guard"
    unless guardStep.advice.condition == decide (rounds < 1000000) do failCase "guard mismatch"
    ctx := guardStep.data
  let again := !stop && rounds < 1000000
  let route := EchoExit.plan stop rounds
  let ticks := resumed.ticks + (if stop then 2 else 3)
  let (.running,whereNext) := Raw.run machine p ⟨ticks,5⟩ resumed route | failCase "route"
  let .block pc :: _ := whereNext.live.stack | failCase "no destination"
  let some (stmt,_) := machine.fetch pc | failCase "instruction"
  unless whereNext.ticks == ticks && stmt.site == (if again then 5 else 50) do failCase "destination"
  let (.abort .steps,_) := Raw.run machine p ⟨ticks-1,5⟩ resumed route | failCase "short route"
  if again then return
  let .ok closed := Machine.perform p ctx stmt.kind | failCase "close"
  let a := EchoClose.net 17
  unless closed.data.calls.live.store.locals[33]? == some (number status .I64) &&
      closed.data.world.history == [.net] && (closed.data.tape 0 a).val.status == -2 do
    failCase "close result"
  let endTicks := ticks + (if parent == 0 then 9 else 10)
  let choices := route ++ EchoClose.choicesFor (parent != 0)
  let (answer,out) := Raw.run machine p ⟨endTicks,5⟩ resumed choices
  let expected := match answer with
    | .running => nested && out.live.fid == 14
    | .returned => !nested
    | _ => false
  unless expected && out.ticks == endTicks && out.saved.isEmpty do failCase "return to parent"
  let (.abort .steps,_) := Raw.run machine p ⟨endTicks-1,5⟩ resumed choices | failCase "short close"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected echo.json"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := EchoLock.decode bs | failCase "decode"
  let some f := p.fns[7]? | failCase "worker"
  let some x := EchoLockStep.position f | failCase "loop"
  unless EchoExit.verifyBytes bs && !EchoExit.verifyBytes (bs ++ [0]) do failCase "release binding"
  let some test := x.loop.body[17]? | failCase "test"
  let .If _ [jump] _ := test.kind | failCase "exit branch"
  for kind in [StmtKind.If (.Copy 7) [jump] [],.If (.Copy 18) [{jump with kind := .Break 1}] []] do
    let code := x.loop.body.set 17 {test with kind}
    let changed := {x with loop := {x.loop with body := code}}
    if (EchoExit.inspect changed).isSome then failCase "wrong stop branch"
  let changed := {x with loop := {x.loop with cond := .Copy 18}}
  if (EchoExit.inspect changed).isSome then failCase "wrong loop guard"
  for nested in [false,true] do
    trial p f x nested false 999999 1 0
    for parent in [0,1] do
      trial p f x nested true 999999 parent (-1)
      trial p f x nested false 1000000 parent 0
  IO.println ("Echo exit, 10 callbacks, 2 restarts, 8 closes, root and nested, " ++
    "18 short budgets, changed branch, guard and bytes rejected")
