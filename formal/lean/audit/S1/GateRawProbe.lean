import GateBytesResult

/-! Decoded regression for GateRaw. This observer uses the window cursor,
    executes the existing call engine and checks its shape after every
    transition. Only the random call consumes a supplied external reply. -/
open Makoto.S1 Schema Raw.Full GateRaw
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

private def obs : Obs := fun _ _ => []

private structure ProbeResult where
  memory : Calls.State
  world : World
  unused : Replies
  value : Option Int
  tests : Nat

private def run (p : Schema.Program) (rs : Replies) : Option ProbeResult := do
  guard (Release.shapeOK p)
  let some f := p.fns[5]? | none
  let budget : Raw.Budget := ⟨24 * (rs.length + 1) + 8,2⟩
  let mut c ← Raw.beginAt Raw.machine p 5
  let mut mem := Calls.boot f 5 (← Calls.prepare p f []) budget
  let mut w := Effects.World.finite [some 9]
  let mut stream := rs
  let mut tests := 0
  for _ in [:36 * (rs.length + 1) + 32] do
    guard (!spent Raw.machine budget c)
    guard (mem.live.fid == c.live.fid && mem.saved.length == c.saved.length)
    let site := Raw.Full.place Raw.machine c.live.stack
    let mut reply : Calls.Change := {data := mem}
    if c.live.fid == 5 && site == 2 then
      let .block win :: _ := c.live.stack | none
      let some (stmt,_) := Raw.machine.fetch win | none
      let r::tail := stream | return ⟨mem,w,[],none,tests⟩
      let (t,u) ← HostLive.step p f stmt.kind obs mem.live.store w r
      reply := {data := {mem with live := {mem.live with store := t}}}
      w := u
      stream := tail
    else
      let .ok d := effectAt Raw.machine Calls.engine p f mem c.live.stack | none
      reply := d
      if c.live.fid == 5 && site == 8 then tests := tests+1
    let event := Raw.step Raw.machine p budget reply.advice c
    mem := reply.data
    guard (Calls.shape p mem)
    guard (mem.acts.all fun a => a.store.inventory.isEmpty)
    c := event.state
    match event.status,reply.result with
    | .running,none => pure ()
    | .returned,some v =>
      guard (Calls.finish p mem v)
      let .node (.number x .U8) [] := v | none
      return ⟨mem,w,stream,some x,tests⟩
    | _,_ => none
  none

private def failCheck {α : Type} (s : String) : IO α := throw (IO.userError s)

def main (args : List String) : IO Unit := do
  let [file] := args | failCheck "expected gate.json"
  let bytes := (← IO.FS.readBinFile file).data.toList
  unless Release.verify bytes do failCheck "draw or callee does not satisfy the trace premises"
  let some p := Release.decode bytes | failCheck "malformed program"
  let some f := p.fns[5]? | failCheck "missing draw"
  let some pred := p.fns[8]? | failCheck "missing predicate"
  let some host := p.fns[9]? | failCheck "missing random"
  unless p.package == "gate" && f.name.modName == "main" && f.name.name == "draw" &&
      pred.name.modName == "selection" && pred.name.name == "accepts" &&
      host.name.modName == "@builtin" && host.name.name == "os_random" do failCheck "different names"
  for (i,changed) in [(5,{f with body := none}), (5,{f with ret := .Bool}),
      (5,{f with params := pred.params}), (5,{f with effects := []}),
      (8,{pred with ret := .Unit}), (8,{pred with body := none}),
      (9,{host with body := some []}), (9,{host with intrinsic := none})] do
    if Release.shapeOK {p with fns := p.fns.set i changed} then failCheck "changed proof premise"
  for n in [0,1,3,256] do
    let rs := List.replicate n GateLoop.zeroReply
    let some wait := run p rs | failCheck "expected to wait"
    unless wait.world.history == List.replicate n Effect.rand && wait.value.isNone &&
        wait.tests == n && wait.unused.isEmpty &&
        (if n == 0 then (GateLive.values wait.memory.live.store).isNone
        else GateLive.values wait.memory.live.store == some (0,0)) do failCheck "wrong waiting state"
    let some last := run p (rs ++ [⟨-4095,[4]⟩,⟨0,[255]⟩,⟨1,[]⟩]) | failCheck "expected return"
    let [⟨1,[]⟩] := last.unused | failCheck "bad suffix"
    unless last.world.history == List.replicate (n+2) Effect.rand && last.value == some 255 &&
        last.tests == n+1 && GateLive.values last.memory.live.store == some (0,255) &&
        (last.memory.live.store.tickets.map (·.dst)) == [8,5] do failCheck "wrong return state"
  let some err := run p [⟨-1,[200]⟩] | failCheck "expected error to retry"
  unless err.value.isNone && err.tests == 0 && GateLive.values err.memory.live.store == some (-1,200)
    do failCheck "error byte incorrectly accepted"
  for bad in [⟨1,[1]⟩,⟨-4096,[1]⟩,⟨-1,[]⟩,⟨0,[1,2]⟩] do
    unless (run p [GateLoop.zeroReply,bad]).isNone do failCheck "bad reply accepted"
  IO.println "gate: full draw control, 9 typed runs, 4 reply and 8 premise refusals OK"
