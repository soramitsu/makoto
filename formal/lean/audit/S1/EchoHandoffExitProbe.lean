import EchoHandoffLeave

/-! Reach the worker's original close or inner loop. A previous signed
    result is deliberately present in the closing destination. -/
open Makoto.S1 Schema Raw Full Goal HostLive
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)
private def obs : Machine.Obs := fun _ _ => []
private def replies (r : Host.Reply) : Machine.Tape obs := fun i a =>
  let reply := if i == 0 && a.op == .Recv then r else ⟨0,[]⟩
  if ok : Host.Admitted obs a.call a.initial reply then ⟨reply,ok⟩ else Host.fallback obs a.call a.initial

private def trial (p : Schema.Program) (f : Func) (b : EchoStart.Body)
    (n u : Nat) (z : Int) : IO Unit := do
  let buf : Host.Bytes := List.replicate 4096 77
  let suffix : Host.Bytes := List.replicate (4096-u) 99
  let r : Host.Reply := ⟨z,suffix⟩
  let sock := 321
  let s := EchoStart.entry sock 37
  let locals := ((s.locals.set 4 (HostLive.encode buf)).set 5 (number u .Usize)).set 6 (number n .U64)
  let locals := (locals.set 33 (number (-15) .I64)).set 34 (number 0 .I64)
  let s := {s with locals := locals, tickets := [⟨4,[],20,4096,0⟩]}
  let receive := n < 1000000 && u < 4096
  let positive := receive && 0 < z
  let steps := if n == 1000000 then 2 else if u == 4096 then 7 else if positive then 17 else 12
  let budget : Budget := ⟨steps,2⟩
  let mut ctx : Machine.Memory obs := ⟨Calls.boot f 7 s budget,Effects.World.finite [some 22],replies r⟩
  let mut c := EchoStart.cursor [] 0 (b.top false)
  for _ in [:32] do
    if c.ticks == steps then
      if let .block win::_ := c.live.stack then
        if (machine.fetch win).isSome then break
    let .ok d := effectAt machine (Machine.engine obs) p f ctx c.live.stack
      | failCase s!"effect {c.ticks}"
    let e := Raw.step machine p budget d.advice c
    let .running := e.status | failCase s!"control {c.ticks}"
    unless Calls.shape p d.data.calls && !d.advice.failed && d.advice.valid && d.result.isNone do
      failCase "changed frame"
    ctx := d.data
    c := e.state
  let .block current::_ := c.live.stack | failCase "expected statement window"
  let some (stmt,_) := machine.fetch current | failCase s!"missing statement {n}/{u}"
  let t := ctx.calls.live.store
  unless spent machine budget c && c.ticks == steps && stmt.site == (if positive then 22 else 50) &&
      t.locals.take 4 == s.locals.take 4 && t.locals.drop 19 == s.locals.drop 19 &&
      t.locals.length == s.locals.length && t.tickets == s.tickets &&
      t.inventory.isEmpty && available t 33 && clear t 33 none do failCase "close frame"
  let expected := if receive then buf.take u ++ suffix else buf
  let used := u + (if receive then z.toNat else 0)
  unless t.locals[4]? == some (HostLive.encode expected) &&
      t.locals[5]? == some (number used .Usize) &&
      ctx.world.history == List.replicate (if receive then 1 else 0) .net do failCase "receive"
  if positive then return
  let some (_,a) := Machine.check p ctx.calls stmt.kind | failCase "close site"
  unless a.op == .NetClose && a.callee == 28 && a.dst == 33 &&
      a.actuals == [.scalar .I64 sock] do failCase "close request"
  let .ok d := Machine.perform p ctx stmt.kind | failCase "close"
  unless d.data.calls.live.store.locals[33]? == some (number 0 .I64) &&
      d.data.world.history == .net :: ctx.world.history do failCase "close result"
  let conflict := {t with tickets := [⟨4,[],33,4096,0⟩]}
  let wrong := {t with locals := t.locals.set 33 (number 0 .U64)}
  for bad in [conflict,wrong] do
    if (Machine.check p (Machine.put ctx.calls bad) stmt.kind).isSome then failCase "invalid close"

def main (args : List String) : IO Unit := do
  let [file] := args | failCase "expected Echo"
  let bytes := (← IO.FS.readBinFile file).data.toList
  let some p := EchoReceive.decode bytes | failCase "decode"
  let some f := p.fns[7]? | failCase "worker"
  let some b := f.body.bind EchoStart.read | failCase "startup sequence"
  unless EchoHandoff.verify p do failCase "handoff"
  for (n,u,z) in [(0,0,0),(999999,4095,-4095),(13,48,-1),(2,4096,0),(1000000,32,0),(47,31,2)] do
    trial p f b n u z
  IO.println "Echo receive exits, 3 nonpositive, 2 guarded, 1 inner, 5 closes, 10 conflicts rejected"
