import EchoParentBridge

/-! Synthetic accept and receive answers on the decoded release, with
    both spawn outcomes. Use the real handoff slots to start the worker. -/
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

private def advance (p : Schema.Program) (f : Func) (b : Budget)
    (c : Raw.Config Window) (ctx : Mem) : IO (Raw.Config Window × Mem) := do
  if spent machine b c then failCase "unexpected step limit"
  let .ok d := effectAt machine (Machine.engine obs) p f ctx c.live.stack
    | failCase s!"worker effect at tick {c.ticks}"
  unless d.result.isNone && !d.advice.failed && d.advice.valid && Calls.shape p d.data.calls do
    failCase s!"worker store at tick {c.ticks}"
  let after := Raw.step machine p b d.advice c
  let .running := after.status | failCase s!"worker control at tick {c.ticks}"
  return (after.state,d.data)

private def trial (p : Schema.Program) (f : Func) (z : Spans) (socket tag got : Int) : IO Unit := do
  let cells : Cells := ⟨42,43,9,by decide⟩
  let buf : Host.Bytes := List.replicate got.toNat 65 ++ List.replicate (4096-got.toNat) 0
  let replies := tape [⟨socket,[]⟩,⟨got,buf⟩]
  let some s := Calls.prepare p f [] | failCase "parent"
  let cap := if tag == 0 then 0 else 1
  let s := {s with locals := (((s.locals.set 3 (number cap .U64)).set 5 (number 11 .I64)).set 21
    (number tag .U64)).set 22 (number 0 .U64)}
  let budget : Budget := ⟨40,2⟩
  let start : Mem := ⟨Calls.boot f 10 s budget,Effects.World.finite [],replies⟩
  let poll ← runPath p start (testPath z cap 0)
  let out ← runPath p poll (replyPath z socket)
  let .ok up := EchoCounter.Accepted.tick f out.calls.live.store | failCase "counter"
  let some (Full.Value.node (.number fd .I64) []) := up.locals[27]? | failCase "accepted fd"
  let some (Full.Value.node (.number task .U64) []) := up.locals[21]? | failCase "parent id"
  unless fd == socket && task == tag && up.locals[22]? == some (number 1 .U64) &&
      out.world.history.length == 1 do failCase "accept"
  let parent := cells.parent fd task
  let attempt := EchoTransfer.launch p (fun _ => false) 2 cells.counterTag
  let some (_,none) := attempt parent ⟨fd,none⟩ | failCase "denial"
  let some (_,some child) := attempt parent ⟨fd,some 8⟩ | failCase "grant"
  if (attempt {parent with grants := {cells := [cells.mu]}} ⟨fd,some 8⟩).isSome ||
      (attempt (cells.parent fd (2^64)) ⟨fd,some 8⟩).isSome ||
      (attempt parent ⟨2^63,some 8⟩).isSome then failCase "missing cell or invalid scalar"
  let some closure := p.fns[14]? | failCase "worker closure"
  let some (Stmt.mk (.Call none (.Fn 7) args []) _ _::_) := closure.body | failCase "worker arguments"
  let some (slots,residue) := Closure.relay child.slots args | failCase "move"
  if (Closure.relay residue args).isSome then failCase "second handoff"
  for i in [:4] do
    unless samePayload (slots i) (EchoShared.child cells.mu cells.atom fd task i) &&
        samePayload (residue i) (EchoClosure.residue fd task i) do failCase "ownership"
  let some (.num .i64 x) := slots 0 | failCase "worker socket"
  let some (.num .u64 y) := slots 3 | failCase "worker parent"
  let some g := p.fns[7]? | failCase "worker"
  let some boot := Raw.beginAt machine p 14 | failCase "initial control"
  let after := Raw.step machine p budget {} boot
  let .running := after.status | failCase "opening"
  unless after.state.live.fid == 7 && after.state.saved.length == 1 do failCase "callee"
  let mut ctx : Mem := ⟨Calls.boot g 7 (EchoStart.entry x y) budget,out.world,out.tape⟩
  let mut c := after.state
  for _ in [:14] do
    let (ctrl,memory) ← advance p g budget c ctx
    ctx := memory
    c := ctrl
  let .block win::_ := c.live.stack | failCase "missing receive"
  let some (k,_) := machine.fetch win | failCase "receive instruction"
  let some (_,site) := Machine.check p ctx.calls k.kind | failCase "prepare"
  unless k.site == 11 && site.op == .Recv && site.call.n == 4096 &&
      site.actuals == (EchoReceive.site socket (List.replicate 4096 0) 0).actuals do
    failCase "receive arguments"
  let (_,result) ← advance p g budget c ctx
  let last := result.calls.live.store
  unless last.locals[11]? == some (number got .I64) && last.locals[4]? == some (HostLive.encode buf) &&
      last.locals[0]? == some (number socket .I64) && last.locals[3]? == some (number tag .U64) &&
      result.world.history.length == 2 do failCase s!"receive reply {got}"

def main (paths : List String) : IO Unit := do
  let [file] := paths | failCase "expected echo.json"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoReceive.decode bs | failCase "decode"
  unless EchoParent.verify p && EchoTransfer.check p && EchoStart.verify p do failCase "program"
  let some f := p.fns[10]? | failCase "entry"
  let some stmt' := f.body.bind (·[21]?) | failCase "loop"
  let .While _ _ _ _ code _ := stmt'.kind | failCase "while"
  let some z := loop (code.take 7) | failCase "accept loop"
  let site := acceptSite 11
  if Host.Admitted obs site.call site.initial ⟨0,[]⟩ then failCase "zero accept reply"
  trial p f z 1 0 (-1)
  trial p f z 71 5 0
  trial p f z 72 0 13
  trial p f z (2^63-1) (2^64-1) 4096
  IO.println ("Echo accept to receive, 4 denials and 4 grants with error, EOF, short and full reads, " ++
    "12 cell and scalar edits, 4 repeated handoffs and zero accept rejected")
