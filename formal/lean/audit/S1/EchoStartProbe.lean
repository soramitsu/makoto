import EchoStartHandoff

/-! Interleave original effect and control steps through the loop guard
    and body prefix. Inspect the actual request on every receive path. -/
open Makoto.S1 Schema Raw Full Goal HostLive EchoStart
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)
private def obs : Machine.Obs := fun _ _ => []
private def tape : Machine.Tape obs := fun _ a => Host.fallback obs a.call a.initial

private def advanceOne (p : Schema.Program) (f : Func) (b : Budget)
    (c : Raw.Config Window) (ctx : Machine.Memory obs) :
    IO (Raw.Config Window × Machine.Memory obs) := do
  if spent machine b c then failCase "unexpected step limit"
  let .ok d := effectAt machine (Machine.engine obs) p f ctx c.live.stack
    | failCase s!"effect at tick {c.ticks}"
  unless d.result.isNone && !d.advice.failed && d.advice.valid &&
      Calls.shape p d.data.calls do failCase s!"ordinary shape at tick {c.ticks}"
  let e := Raw.step machine p b d.advice c
  let .running := e.status | failCase s!"control at tick {c.ticks}"
  return (e.state,d.data)

private def trial (p : Schema.Program) (f : Func) (b : Body) (initial : Bool)
    (n u : Nat) : IO Nat := do
  let buf : Host.Bytes := List.replicate 4096 (if initial then 0 else 79)
  let s := entry 17 1
  let locals := ((s.locals.set 4 (HostLive.encode buf)).set 5 (number u .Usize)).set 6 (number n .U64)
  let s := if initial then s else
    {s with locals := locals.set 11 (number (-1) .I64),tickets := [⟨4,[],20,4096,0⟩]}
  let expired := n == 1000000
  let full := u == 4096
  let base := if initial then 4 else 0
  let steps := base + if expired then 2 else if full then 7 else 6
  let budget : Budget := ⟨steps,2⟩
  let mut ctx : Machine.Memory obs := ⟨Calls.boot f 7 s budget,Effects.World.finite [some 91],tape⟩
  let mut c := if initial then cursor [] 0 [.block ⟨b.code,0⟩] else cursor [] 0 (b.top false)
  let visits := base + if expired then 4 else 9
  for _ in [:visits] do
    let (after,data) ← advanceOne p f budget c ctx
    ctx := data
    c := after
  let out := ctx.calls.live.store
  let some (stmt,_) := (match c.live.stack with
    | .block w::_ => machine.fetch w
    | _ => none)
    | failCase "missing next instruction"
  let next := if expired || full then 50 else 10
  unless c.ticks == steps && stmt.site == next && spent machine budget c &&
      out.locals[0]? == some (number 17 .I64) && out.locals[3]? == some (number 1 .U64) &&
      out.locals[4]? == some (HostLive.encode buf) && out.locals[5]? == some (number u .Usize) &&
      out.locals[6]? == some (number (if expired then n else n+1) .U64) &&
      out.tickets == s.tickets && ctx.world.history.isEmpty do failCase "counter or arrival"
  if next == 10 then
    let (after,data) ← advanceOne p f {budget with steps := steps+1} c ctx
    let .block win::_ := after.live.stack | failCase "missing receive window"
    let some (call,_) := machine.fetch win | failCase "missing receive"
    let some (_,a) := Machine.check p data.calls call.kind | failCase "unprepared receive"
    unless call.site == 11 && a.op == .Recv && a.callee == 29 &&
        a.actuals == (EchoReceive.site 17 buf u).actuals && a.call.n == 4096-u &&
        0 < a.call.n && a.call.start == u do failCase "receive operands"
  return next

private def reject (p : Schema.Program) (f : Func) (b : Body) : IO Unit := do
  let check := fun code => EchoStart.verify {p with fns := p.fns.set 7 {f with body := some code}}
  let l := b.loop
  let change := fun i => Stmt.mk (.Break 0) i b.arraySpan
  for i in [:4] do
    if check (b.code.set i (change i)) then failCase "changed startup"
  let variant := fun head body =>
    b.code.set 3 ⟨.While head (.Copy 7) l.inv l.dec body l.unroll,3,b.loopSpan⟩
  if check (variant [change 4] l.body) then failCase "changed guard"
  for i in [:4] do
    if check (variant l.head (l.body.set i (change (5+i)))) then failCase "changed body"
  let nested := l.body.set 3 ⟨.If (.Copy 9) [⟨.Continue 0,9,l.breakSpan⟩] [],8,l.ifSpan⟩
  if check (variant l.head nested) then failCase "changed break"
  let some d := f.locals[6]? | failCase "counter declaration"
  let changed := {f with locals := f.locals.set 6 {d with isMutable := false}}
  if EchoStart.verify {p with fns := p.fns.set 7 changed} then failCase "immutable round index"

def main (args : List String) : IO Unit := do
  let [file] := args | failCase "expected Echo"
  let bytes := (← IO.FS.readBinFile file).data.toList
  let some p := EchoReceive.decode bytes | failCase "decode"
  let some f := p.fns[7]? | failCase "worker"
  let some b := f.body.bind EchoStart.read | failCase "startup sequence"
  unless EchoStart.verify p do failCase "worker certificate"
  reject p f b
  let first ← trial p f b true 0 0
  unless first == 10 do failCase "first receive"
  let mut reads := 0
  let mut exits := 0
  for n in [0,1,999999,1000000] do
    for u in [0,17,4095,4096] do
      let next ← trial p f b false n u
      if next == 10 then reads := reads+1 else exits := exits+1
  unless reads == 9 && exits == 7 do failCase "branch counts"
  IO.println "Echo worker startup, 1 first receive, 9 later receives, 7 loop exits, 11 edits rejected"
