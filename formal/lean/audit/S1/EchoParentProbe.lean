import EchoParentRun

/-! Synthetic admitted replies exercise the original port readers and
    constructor, both allocation decisions, and actual parent actions.
    This probe performs no network I/O. -/
open Makoto.S1 Schema Raw Full Goal HostLive StaticFlow EchoParent
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)
private def obs : Machine.Obs := fun _ _ => []
private abbrev Mem := Machine.Memory obs
private def tape (answers : List Host.Reply) : Machine.Tape obs := fun n site =>
  let r := answers[n]?.getD ⟨-4095,[]⟩
  if ok : Host.Admitted obs site.call site.initial r then ⟨r,ok⟩
  else Host.fallback obs site.call site.initial

private def step (p : Schema.Program) (ctx : Mem) (kind : StmtKind) (cond := false) : IO Mem := do
  let .ok d := Machine.perform p ctx kind | failCase "parent action"
  unless d.result.isNone && d.advice.condition == cond && d.advice.valid && !d.advice.failed do
    failCase "parent advice"
  return d.data

private def runPath (p : Schema.Program) (ctx : Mem)
    (ops : List (Nat × StmtKind × Advice)) : IO Mem := do
  let mut current := ctx
  for (_,kind,advice) in ops do current ← step p current kind advice.condition
  return current

private def invoke (p : Schema.Program) (ctx : Mem) (i j : Nat) (expected : Full.Value) : IO Mem := do
  let some g := p.fns[i]? | failCase "missing function"
  let some c := Raw.beginAt Raw.machine p i | failCase "control"
  let some s := Calls.prepare p g [] | failCase "arguments"
  let k := StmtKind.Call (some j) (.Fn i) [] []
  let .error .limit := Machine.perform p {ctx with calls := {ctx.calls with room := 0}} k
    | failCase "depth"
  let opened ← step p ctx k
  unless opened.calls.live.fid == i && opened.calls.live.store.locals == s.locals &&
      opened.calls.room + 1 == ctx.calls.room && opened.calls.saved.length == 1 do failCase "opening"
  let b : Budget := ⟨256,2⟩
  let child : Mem := ⟨Calls.boot g i s b,ctx.world,ctx.tape⟩
  let .success out := Full.drive Raw.machine (Machine.engine obs) p g b 1024 c child
    | failCase s!"body {i}"
  unless out.value == expected && Calls.finish p out.memory.calls out.value do
    failCase s!"return value {i}"
  let .ok back := Calls.answer p opened.calls out.memory.calls.live.store out.value
    | failCase s!"restoration {i}"
  unless back.data.live.fid == 10 && back.data.live.store.locals[j]? == some expected &&
      back.data.room == ctx.calls.room && back.data.saved.isEmpty do failCase "saved parent"
  return ⟨back.data,out.memory.world,out.memory.tape⟩

private def trial (p : Schema.Program) (f : Func) (a : FailureSpans) (d : SetupSpans) (z : Spans)
    (fd : Int) (grants cap : Nat) (socket : Int) : IO Unit := do
  let some s := Calls.prepare p f [] | failCase "entry"
  let port : Host.Reply := ⟨4,[56,48,56,48,0,0,0,0]⟩
  let count : Host.Reply := if cap == 0 then ⟨-2,List.replicate 8 0⟩ else ⟨1,[49,0,0,0,0,0,0,0]⟩
  let input := tape [port,count,⟨fd,[]⟩,⟨socket,[]⟩,⟨23,[]⟩]
  let initial : Mem := ⟨Calls.boot f 10 s ⟨500,3⟩,Effects.World.finite [],input⟩
  let t ← invoke p initial 8 0 (number 8080 .U16)
  let t ← step p t (.Let 1 (.Use (.Copy 0)))
  let t ← invoke p t 9 2 (number cap .U64)
  let t ← step p t (.Let 3 (.Use (.Copy 2)))
  let some (_,site) := Machine.check p t.calls listenOp | failCase "listen"
  unless site.op == .Listen && site.actuals == (listenSite 8080).actuals &&
      t.world.history.length == 2 do failCase "listen arguments"
  let t ← runPath p t (listenPath a fd)
  unless t.calls.live.store.locals[5]? == some (number fd .I64) &&
      t.world.history.length == 3 do failCase "listen reply"
  if fd < 0 then
    let t ← step p t (.Call none (.Fn 3) textArgs [])
    let t ← step p t (.Call none (.Fn 4) [] [])
    let .ok out := Machine.perform p t (.Return (some (.Const (.Int "1" .U8))))
      | failCase "listener exit"
    unless out.result == some (number 1 .U8) do failCase "listener error code"
    return
  let t ← invoke p t 15 7 (EchoLock.stats 0 0)
  let some (stats,moved) := readOperand t.calls.live.store (.Move 7) | failCase "stats move"
  unless stats == EchoLock.stats 0 0 && moved.locals[7]? == some Full.empty do failCase "moved value"
  let mu : SharedCells.Handle := ⟨1,.mutex,1⟩
  let atom : SharedCells.Handle := ⟨2,.atomic,2⟩
  let some (cursor,result) := EchoShared.run (fun i => i < 13+grants) mu atom EchoShared.setup 13 []
    | failCase "shared setup"
  if grants < 2 then
    let .exit "2" [] := result | failCase "allocation failure"
    unless cursor == 14+grants do failCase "allocation cursor"
    return
  let .more _ := result | failCase "shared cells"
  unless cursor == 15 do failCase "allocation count"
  let t := {t with calls := Machine.put t.calls moved}
  let t ← step p t (.Let 18 (testZero .Eq))
  let t ← step p t (.If (.Copy 18) (noWake d) (wake d)) (cap == 0)
  let mut current := t
  if cap == 0 then
    current ← step p t (.Let 19 zero)
  else
    let sch : Sync.Scheduler := ⟨.linuxWindows,0,1,{},fun _ => none⟩
    let (_, .returned (.num .u64 id)) := Sync.run sch .taskCurrent | failCase "task identity"
    let some store := Full.assign t.calls.live.store ⟨20,[]⟩ (number id .U64) | failCase "identity write"
    current ← step p {t with calls := Machine.put t.calls store} (.Let 19 (.Use (.Copy 20)))
  current ← runPath p current seedPath
  unless current.calls.live.store.locals[21]? == some (number cap .U64) &&
      current.calls.live.store.locals[22]? == some (number 0 .U64) do failCase "seed"
  for next in (if socket < 0 then [socket,23] else [socket]) do
    current ← runPath p current (testPath z cap 0)
    let some (_,site) := Machine.check p current.calls acceptOp | failCase "accept"
    unless site.op == .Accept && site.actuals == (acceptSite fd).actuals do failCase "accept arguments"
    current ← runPath p current (replyPath z next)
    unless current.calls.live.store.locals[27]? == some (number next .I64) &&
        current.calls.live.store.locals[22]? == some (number 0 .U64) do failCase "accept reply"
  let .ok counterOut := EchoCounter.Accepted.tick f current.calls.live.store | failCase "attempt"
  unless counterOut.locals[22]? == some (number 1 .U64) do failCase "counter"
  current ← runPath p {current with calls := Machine.put current.calls counterOut} (testPath z cap 1)
  unless current.calls.live.store.locals[24]? == some (Full.bit (decide (cap = 1))) &&
      current.world.history.length == (if socket < 0 then 5 else 4) do failCase "poll or tape"

def main (paths : List String) : IO Unit := do
  let [file] := paths | failCase "expected echo.json"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoReceive.decode bs | failCase "decode"
  let some f := p.fns[10]? | failCase "entry"
  let some body := f.body | failCase "body"
  let some whileStmt := body[21]? | failCase "loop"
  let .While hd guard inv dec code hints := whileStmt.kind | failCase "while"
  let some a := opening (body.take 9) | failCase "startup"
  let some d := setup ((body.drop 17).take 4) | failCase "setup"
  let some z := loop (code.take 7) | failCase "accept loop"
  unless EchoParent.verifyBytes bs && !EchoParent.verifyBytes (bs ++ [0]) do failCase "bytes"
  for i in List.range 22 do
    let bad := body.set i ⟨.Break 0,i,whileStmt.span⟩
    if EchoParent.verify {p with fns := p.fns.set 10 {f with body := some bad}} then
      failCase s!"changed main statement {i}"
  for i in List.range 10 do
    let changed := code.set i ⟨.Break 0,i,whileStmt.span⟩
    let bad := body.set 21 {whileStmt with kind := .While hd guard inv dec changed hints}
    if EchoParent.verify {p with fns := p.fns.set 10 {f with body := some bad}} then
      failCase s!"changed accept statement {i}"
  for i in [25,27,35] do
    let some g := p.fns[i]? | failCase "target"
    if EchoParent.verify {p with fns := p.fns.set i {g with intrinsic := none}} then failCase "intrinsic"
  if EchoParent.verify {p with consts := p.consts.take 5} then failCase "missing address"
  trial p f a d z (-1) 0 0 0
  trial p f a d z 7 0 1 0
  trial p f a d z 7 1 0 0
  trial p f a d z 7 2 0 18
  trial p f a d z 7 2 1 (-2)
  IO.println ("Echo parent, 5 setups, listener error, both allocation failures, 3 accepts including retry, " ++
    "32 instruction edits, 3 intrinsics, missing loopback, depth and changed bytes rejected")
