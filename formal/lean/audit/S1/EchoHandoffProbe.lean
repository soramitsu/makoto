import EchoHandoffClear

/-! Replay the actual worker until a frame call or receive break. Check
    stale local values are replaced and only the reported bytes lent. -/
open Makoto.S1 Schema Raw Full Goal HostLive
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)
private def obs : Machine.Obs := fun _ _ => []
private def tape (reply : Host.Reply) : Machine.Tape obs := fun i a =>
  let r := if i == 0 then reply else {reply with status := -2}
  if ok : Host.Admitted obs a.call a.initial r then ⟨r,ok⟩ else Host.fallback obs a.call a.initial

private def trial (p : Schema.Program) (f : Func) (b : EchoStart.Body)
    (n u : Nat) (z : Int) : IO Unit := do
  let buf : Host.Bytes := List.replicate 4096 65
  let delta : Host.Bytes := List.replicate z.toNat 90
  let suffix := delta ++ List.replicate (4096-u-z.toNat) 33
  let reply : Host.Reply := ⟨z,suffix⟩
  let a := EchoReceive.site 17 buf u
  unless decide (Host.Admitted obs a.call a.initial reply) do failCase "inadmissible receive"
  let s := EchoStart.entry 17 91
  let locals := ((s.locals.set 4 (HostLive.encode buf)).set 5 (number u .Usize)).set 6 (number n .U64)
  let locals := ((locals.set 16 (number 23 .U64)).set 17 (number 87 .U64)).set 18 (Full.bit true)
  let s := {s with
    locals := locals.set 11 (number (-1) .I64)
    tickets := [⟨4,[],17,4096,2⟩,⟨4,[],18,4096,3⟩,⟨4,[],20,4096,5⟩]}
  let budget : Budget := ⟨36,2⟩
  let mut ctx : Machine.Memory obs := ⟨Calls.boot f 7 s budget,Effects.World.finite [some 91],tape reply⟩
  let mut c := EchoStart.cursor [] 0 (b.top false)
  let mut seen := []
  let mut reached := false
  for _ in [:40] do
    let x := ctx.calls
    if x.live.fid == 20 then
      unless 0 < z && x.live.views == [0] && x.live.dst == some 22 &&
          x.live.store.locals.take 2 == EchoFrameInput.args (HostBuffers.integers (buf.take u ++ delta)) 4096 &&
          x.saved.length == 1 && c.live.fid == 20 && c.saved.length == 1 do failCase "loan"
      reached := true
      break
    if let .block win::_ := c.live.stack then
      if let some (stmt,_) := machine.fetch win then
        let q := x.live.store
        let here := stmt.site
        if here == 22 || here == 50 then
          unless (here == 22) == decide (0 < z) && q.locals.length == 38 &&
              q.locals[0]? == some (number 17 .I64) && q.locals[3]? == some (number 91 .U64) &&
              q.locals[4]? == some (HostLive.encode (buf.take u ++ suffix)) &&
              q.locals[5]? == some (number (u+z.toNat : Nat) .Usize) &&
              q.locals[6]? == some (number (n+1 : Nat) .U64) && q.inventory.isEmpty &&
              ctx.world.history == [.net] && (ctx.tape 0 a).val.status == -2 do failCase "receive frame"
          if here == 50 then
            unless q.locals[17]? == some (number 87 .U64) && q.locals[18]? == some (Full.bit true) &&
                q.tickets == s.tickets do failCase "unexpected reset"
            reached := true
            break
          unless q.locals[16]? == some (number z .U64) && q.locals[17]? == some (number 0 .U64) &&
              q.locals[18]? == some (Full.bit false) &&
              q.tickets == [⟨4,[],20,4096,5⟩] && available q 11 &&
              clear q 11 (some 4) && clear q 33 none do failCase "inner counters"
        seen := seen ++ [here]
    let .ok d := effectAt machine (Machine.engine obs) p f ctx c.live.stack
      | failCase s!"effect after {seen}"
    unless d.result.isNone && !d.advice.failed && d.advice.valid &&
        Calls.shape p d.data.calls do failCase s!"shape after {seen}"
    let e := Raw.step machine p budget d.advice c
    let .running := e.status | failCase s!"control after {seen}"
    c := e.state
    ctx := d.data
  let expected := [4,5,6,7,8,10,11,12,13,14] ++ if z ≤ 0 then [15]
    else [16,17,18,19,20,21,22,23,24,25]
  unless seen == expected && reached do failCase s!"order {seen}"

private def reject (p : Schema.Program) (f : Func) (b : EchoStart.Body) : IO Unit := do
  for (i,k) in [(9,StmtKind.Let 17 (.Use (.Const (.Int "1" .U64)))),
      (10,.Let 18 (.Use (.Const (.Bool true))))] do
    let some x := b.loop.tail[i]? | failCase "missing reset"
    let tail := b.loop.tail.set i {x with kind := k}
    let bad := {b with loop := {b.loop with tail := tail}}
    let q := {p with fns := p.fns.set 7 {f with body := some bad.code}}
    unless EchoStart.verify q && EchoFrameCall.verify q && !EchoHandoff.verify q do
      failCase "reset mutation not isolated"
  for i in [16,17,18] do
    let some x := f.locals[i]? | failCase "missing local"
    let q := {f with locals := f.locals.set i {x with ty := .Int .I64}}
    if EchoHandoff.verify {p with fns := p.fns.set 7 q} then failCase "changed type"

def main (args : List String) : IO Unit := do
  let [file] := args | failCase "expected Echo"
  let bytes := (← IO.FS.readBinFile file).data.toList
  let some p := EchoReceive.decode bytes | failCase "decode"
  let some f := p.fns[7]? | failCase "worker"
  let some b := f.body.bind EchoStart.read | failCase "startup sequence"
  unless EchoHandoff.verifyBytes bytes && !EchoHandoff.verifyBytes (bytes ++ [0]) do
    failCase "worker bytes"
  reject p f b
  for (n,u,z) in [(0,0,1),(1,0,4096),(20,17,19),(999999,4095,1),(24,1,0),(999999,57,-4095)] do
    trial p f b n u z
  IO.println "Echo receive handoff, 4 frame calls, 2 receive breaks, 6 edits rejected"
