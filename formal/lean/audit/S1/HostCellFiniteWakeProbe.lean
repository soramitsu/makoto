import HostCellFiniteService
import HostCellFiniteWake

/-! Run the actual worker action and its unpark target on reviewed
    Echo Core. Alternate old words exercise local continuations.
    Cooperative metadata is tested separately from the task pool. -/
open Makoto.S1 Schema Raw Full Goal HostLive StaticFlow CellStep Mutex Accept
open HostReserve.VC.Package.Echo.Parent (grant)
set_option autoImplicit false
set_option maxRecDepth 8192

private def failTest {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("finite wake " ++ msg))

private def codes : Cooperative.Codes Raw.Full.Value :=
  ⟨number 0 .I64,number (-1) .I64,number 1 .I64⟩

private def trial (p : Schema.Program) (w q : Mutex.Start) (x : Int) : IO Unit := do
  let words := (CellStep.store q).locals
  unless q.ctrl.ticks == 20 && q.ctrl.live.fid == 7 &&
      q.data.host.world.history.length == w.data.host.world.history.length+2 &&
      words[3]? == some (EchoCounter.word 1) && words[11]? == some (number (-1) .I64) &&
      words[34]? == some (number (WorkerTurn.second w).status .I64) &&
      words[35]? == some (EchoCounter.word x) do failTest "read, close or fetch-add"
  let some m := WorkerTurn.perform p WorkerTurn.scalarOps q.data.host | failTest "scalar operations"
  let some v := Finite.Wake.signal m | failTest "missed nonzero branch"
  let some n := EchoStart.run p Finite.budget Finite.Wake.before q.ctrl | failTest "site 56"
  unless n.ticks == 23 && Finite.Wake.target p n v == some 1 &&
      v.calls.live.store.locals[36]? == some (EchoCounter.word x) &&
      v.calls.live.store.locals[37]? == some (bit true) do failTest "unpark request"
  let some (1,vacant) := Finite.Wake.exit p q | failTest "missing target or return"
  for i in [:38] do
    if (vacant i).isSome then failTest s!"handle remained in slot {i}"

private def exercise (p : Schema.Program) (q : Mutex.Start) : IO Unit := do
  let stages : List EchoWake.Stage :=
    [.load false,.load true,.test (EchoCounter.word 0) false,.test (EchoCounter.word 1) true,
     .park false,.park true,.waiting,.woken false,.woken true,.stop false,.stop true]
  for stage in stages do
    let parent := EchoWake.statusOf codes stage
    let some got := Finite.Wake.deliver p q codes parent | failTest "lost parent"
    let out := EchoWake.statusOf codes (EchoWake.post stage)
    unless got.id == 1 && got.wait == out.wait && got.wake == out.wake && got.permit == out.permit &&
        !got.cancelled && !got.detached && got.result.isNone do failTest "wrong wake transition"
    match stage with
    | .park _ =>
      let (ready,value) := Cooperative.park codes 128 Cooperative.never got
      unless ready.wait == .ready && !ready.permit && value == some codes.ok do
        failTest "lost early permit"
    | .waiting | .woken _ =>
      let ready := Cooperative.resume (fun _ x => x) ⟨got,Raw.Full.unit⟩
      unless ready.continuation == codes.ok && ready.status.wake.isNone &&
          ready.status.permit == out.permit do failTest "wake delivery"
    | _ => pure ()
  IO.println s!"Echo finite wake delivered to task 1 in {stages.length} cooperative parent states."

private def parentAt (q : Mutex.Start) (value : Raw.Full.Value) : Mutex.Start :=
  let calls := HostLive.Machine.put q.data.host.calls (EchoCounter.put (CellStep.store q) 3 value)
  WorkerTurn.install q q.ctrl {q.data.host with calls}

private def controls (p : Schema.Program) (q : Mutex.Start) : IO Unit := do
  for v in [EchoCounter.word 0,number 1 .I64,EchoCounter.word (-1),EchoCounter.word (2^64)] do
    if (Finite.Wake.exit p (parentAt q v)).isSome then failTest "invalid wake operand"
  let alternate := parentAt q (EchoCounter.word 2)
  let some (2,_) := Finite.Wake.exit p alternate | failTest "hardcoded target"
  let main := EchoWake.statusOf codes .waiting
  let other := {main with id := 2}
  if (Finite.Wake.deliver p q codes other).isSome ||
      (Finite.Wake.deliver p alternate codes main).isSome then failTest "wrong parent"
  let some moved := Finite.Wake.deliver p alternate codes other | failTest "alternate parent"
  unless moved.id == 2 && moved.wake == some codes.ok do failTest "alternate delivery"

  let [.block ⟨body,7⟩] := q.ctrl.live.stack | failTest "suffix window"
  let some branchStmt := body[9]? | failTest "site 55"
  let .If op [call] skip := branchStmt.kind | failTest "notify arm"
  for edit in [{call with site := 55},{call with kind := .Call none (.Fn 38) [.Value (.Copy 35)] []},
      {call with kind := .Call none (.Fn 21) [.Value (.Copy 3)] []}] do
    let changed := body.set 9 {branchStmt with kind := .If op [edit] skip}
    let frame := {q.ctrl.live with stack := [.block ⟨changed,7⟩]}
    let bad := {q with ctrl := {q.ctrl with live := frame}}
    if (Finite.Wake.exit p bad).isSome then failTest "changed notify call"
  let some decl := p.fns[38]? | failTest "unpark declaration"
  let bad := {p with fns := p.fns.set 38 {decl with intrinsic := none}}
  if (Finite.Wake.exit bad q).isSome then failTest "missing unpark intrinsic"
  IO.println "Echo finite wake refused 4 operands, 2 wrong recipients, 3 call edits and 1 missing intrinsic."

def main (args : List String) : IO Unit := do
  let [path] := args | failTest "expected Echo Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some (p,s,_,child) := Finite.serviceCheck bs | failTest "reviewed service"
  let some w := Child.enter p Finite.budget child | failTest "worker entry"
  let .atomic 2 3 op := Finite.service p w | failTest "worker did not request the counter"
  let .fetchAddWrap delta k := op | failTest "expected fetch-add"
  unless delta == EchoCounter.word 1 &&
      Tasks.Selection.readCell (s.finished grant) 2 .atomic 3 == some (EchoCounter.word 0) do
    failTest "wrong increment or initial value"

  let cases : List Int := [0,1,7,2^63,2^64-1]
  for x in cases do
    let (q,value) := Tasks.Atomic.commit AtomicWords.add (EchoCounter.word x) op
    unless value == EchoCounter.word ((x+1) % (2:Int)^64) do failTest "counter wrap"
    trial p w q x
  IO.println s!"Echo finite service passed {cases.length} fetch-add continuations through site 56 and tick 28."
  let q := k (EchoCounter.word 0)
  exercise p q
  controls p q
