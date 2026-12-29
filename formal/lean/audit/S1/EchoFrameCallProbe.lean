import EchoFrameCallCode

/-! Use actual worker actions with selected child results to test the
    two boundaries, including rejected loans and depth exhaustion. -/
open Makoto.S1 Schema Raw Full Goal HostLive
open Makoto.S1.Raw.Full.Goal.EchoFrameCall
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)
private def obs : Machine.Obs := fun _ _ => []
private def tape : Machine.Tape obs := fun _ a => Host.fallback obs a.call a.initial

private def trial (p : Schema.Program) (f : Func) (a : Spans)
    (u : Nat) (line : Option Nat) (sent : Nat) : IO Unit := do
  let xs : List Int := List.replicate 4096 65
  let xs := if let some i := line then xs.set i 10 else xs
  let locals := (List.replicate f.locals.length Full.empty).set 0 (number 17 .I64)
  let locals := (locals.set 4 (EchoParse.input xs)).set 5 (number u .Usize)
  let s : Store := ⟨(locals.set 17 (number 0 .U64)).set 18 (Full.bit false),[],
    [⟨4,[],20,4096,999⟩,⟨4,[],21,4096,999⟩]⟩
  let w := Effects.World.finite [some 31]
  let m : Calls.State := ⟨⟨7,s,[],[],none⟩,Calls.noInput,[],1⟩
  let .ok hd := Machine.perform p ⟨m,w,tape⟩ (.Let 19 headOp) | failCase "site 23"
  let active := hd.data.calls.live.store
  unless (readOperand active (.Copy 19)).map Prod.fst == some (Full.bit (decide (0 < u))) do
    failCase "guard"
  if u == 0 then return
  let .ok got := Machine.perform p hd.data checkOp | failCase "site 24"
  let checked := got.data.calls.live.store
  unless checked.tickets == [⟨4,[],20,4096,0⟩,⟨4,[],21,4096,u⟩] do failCase "ticket renewal"
  for i in [20,21] do
    let missing := {checked with tickets := checked.tickets.filter (·.dst != i)}
    let .error .invalid := Machine.perform p ⟨Machine.put m missing,w,tape⟩ frameOp
      | failCase "missing ticket"
  let .error .limit := Machine.perform p {got.data with calls := {got.data.calls with room := 0}} frameOp
    | failCase "frame limit"
  let .ok frame := Machine.perform p got.data frameOp | failCase "site 25"
  let child := frame.data.calls
  unless child.live.fid == 20 && child.live.views == [0] && child.live.dst == some 22 &&
      child.live.store.locals.take 2 == EchoFrameInput.args (xs.take u) 4096 &&
      child.saved.length == 1 && child.room == 0 do failCase "frame arguments"
  let k := EchoBuffer.first xs u
  let .ok answer := Calls.answer p child child.live.store (number k .Usize) | failCase "frame return"
  let mut ctx : Machine.Memory obs := ⟨answer.data,w,tape⟩
  let mut seen := []
  for (site,kind,advice) in path a k do
    let .ok d := Machine.perform p ctx kind | failCase s!"site {site}"
    unless d.result.isNone && d.advice.condition == advice.condition &&
        d.advice.valid && !d.advice.failed do failCase "branch advice"
    ctx := d.data
    seen := seen ++ [site]
  let out := ctx.calls.live.store
  unless out.locals[23]? == some (number k .Usize) &&
      out.locals[18]? == some (Full.bit (decide (k = EchoBuffer.overflow))) &&
      out.locals[4]? == some (EchoParse.input xs) && ctx.calls.live.fid == 7 &&
      ctx.calls.room == 1 && ctx.calls.saved.isEmpty do failCase "worker resume"
  if k == 0 || k == EchoBuffer.overflow then
    let exit := if k == 0 then [26,27,28,29] else [26,27,28,30,31,32,33]
    unless seen == exit && out.locals[26]? == some Full.empty do failCase "early exit"
    return
  unless seen == [26,27,28,30,31,34] && sent ≤ k && k ≤ u do failCase "send path"
  let .error .limit := Machine.perform p {ctx with calls := {ctx.calls with room := 0}} sendOp
    | failCase "sender limit"
  let .ok opening := Machine.perform p ctx sendOp | failCase "site 35"
  let sender := opening.data.calls
  let some parent := sender.saved[0]? | failCase "sender parent"
  unless sender.live.fid == 5 && sender.live.views == [1] && sender.live.dst == some 27 &&
      sender.live.store.locals.take 4 == StaticFlow.EchoSend.args 17 xs k &&
      parent.store.locals[26]? == some Full.empty && sender.room == 0 do failCase "sender arguments"
  let progress := Full.Value.node (.record 0) [number k .Usize,number sent .Usize,number 1 .I64]
  let done := EchoReceive.put sender.live.store 3 progress
  let .ok resumed := Calls.answer p sender done (number sent .Usize) | failCase "sender return"
  let back := resumed.data.live.store
  unless resumed.data.live.fid == 7 && resumed.data.saved.isEmpty && resumed.data.room == 1 &&
      back.locals[4]? == some (EchoParse.input xs) && back.locals[26]? == some progress &&
      back.locals[27]? == some (number sent .Usize) do failCase "progress restoration"

def main (paths : List String) : IO Unit := do
  let [file] := paths | failCase "expected echo.json"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoReceive.decode bs | failCase "decode"
  let some f := p.fns[7]? | failCase "worker"
  let some body := f.body | failCase "worker body"
  let some outLoop := body[3]? | failCase "outer"
  let .While a b c d outer e := outLoop.kind | failCase "outer kind"
  let sp := outLoop.span
  let some inLoop := outer[15]? | failCase "inner"
  let .While hd condition invs dec inner hints := inLoop.kind | failCase "inner kind"
  let some spans := recognize (inner.take 9) | failCase "worker call region"
  unless verifyBytes bs && !verifyBytes (bs ++ [0]) do failCase "release bytes"
  for i in List.range 10 do
    let bad := Stmt.mk (.Break 0) (23+i) sp
    let changed := if i == 0 then inner else inner.set (i-1) bad
    let header := if i == 0 then [bad] else hd
    let loop := outer.set 15 ⟨.While header condition invs dec changed hints,inLoop.site,inLoop.span⟩
    let code := body.set 3 ⟨.While a b c d loop e,outLoop.site,sp⟩
    if verify {p with fns := p.fns.set 7 {f with body := some code}} then
      failCase s!"changed worker operation {i}"
  for i in [5,20] do
    let some g := p.fns[i]? | failCase "callee"
    if verify {p with fns := p.fns.set i {g with params := []}} then failCase "changed borrow"
  trial p f spans 0 none 0
  trial p f spans 1 (some 1) 0
  trial p f spans 4095 (some 4095) 0
  trial p f spans 4096 none 0
  trial p f spans 2 (some 0) 0
  trial p f spans 9 (some 4) 3
  trial p f spans 4096 (some 4095) 4096
  IO.println ("Echo frame calls, 7 guard checks, 6 frame and 3 sender openings with selected returns, " ++
    "missing tickets, exhausted depth, 10 code edits, 2 signatures and changed bytes rejected")
