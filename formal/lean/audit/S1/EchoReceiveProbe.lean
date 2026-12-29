import EchoReceiveCode

/-! Exercise both paths on emitted Core with a changed suffix even on
    error. The caller provides a live frame at the receive boundary. -/
open Makoto.S1 Schema Raw Full Goal HostLive
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)
private def obs : Machine.Obs := fun _ _ => []
private def tape (reply : Host.Reply) : Machine.Tape obs := fun i a =>
  let r := if i == 0 then reply else {reply with status := -2}
  if ok : Host.Admitted obs a.call a.initial r then ⟨r,ok⟩ else Host.fallback obs a.call a.initial

private def trial (p : Schema.Program) (f : Func) (span : Schema.Span) (u : Nat)
    (z : Int) : IO Unit := do
  let bs : Host.Bytes := List.replicate 4096 65
  let tail : Host.Bytes := List.replicate (4096-u) 90
  let reply : Host.Reply := ⟨z,tail⟩
  let a := EchoReceive.site 17 bs u
  let w := Effects.World.finite [some 31]
  let locals := (List.replicate f.locals.length Full.empty).set 0 (number 17 .I64)
  let locals := (locals.set 4 (HostLive.encode bs)).set 5 (number u .Usize)
  let locals := if u == 0 then locals else locals.set 11 (number (-2) .I64)
  let s : Store := ⟨locals,[],[⟨4,[],20,4096,0⟩]⟩
  let m : Calls.State := ⟨⟨7,s,[],[],none⟩,Calls.noInput,[],1⟩
  let mut ctx : Machine.Memory obs := ⟨m,w,tape reply⟩
  unless decide (Host.Admitted obs a.call a.initial reply) do failCase s!"not admitted {u}/{z}"
  let exit := decide (z ≤ 0)
  let ops := EchoReceive.path span exit
  for (site,k,advice) in ops do
    if site == 11 then
      let some (_,actual) := Machine.check p ctx.calls k | failCase "prepare"
      unless actual.actuals == a.actuals && actual.callee == 29 && actual.dst == 11 &&
          actual.slot == some 4 && actual.op == .Recv do failCase "operands"
    let .ok d := Machine.perform p ctx k | failCase s!"failed at {site}"
    unless d.result.isNone && d.advice.condition == advice.condition &&
        d.advice.valid && !d.advice.failed do failCase s!"unexpected advice at {site}"
    ctx := d.data
  let out := ctx.calls.live.store
  let got := if exit then Full.empty else number z .U64
  unless ops.length == (if exit then 6 else 9) && out.locals[0]? == some (number 17 .I64) &&
      out.locals[4]? == some (HostLive.encode (bs.take u ++ tail)) &&
      out.locals[5]? == some (number (u + z.toNat : Nat) .Usize) &&
      out.locals[10]? == some (number (4096-u : Nat) .Usize) &&
      out.locals[11]? == some (number z .I64) && out.locals[12]? == some (number z .I64) &&
      out.locals[13]? == some (Full.bit exit) && out.locals[16]? == some got &&
      out.tickets == s.tickets && out.inventory.isEmpty && ctx.world.history == [.net] &&
      ctx.world.input 0 == some 31 && (ctx.tape 0 a).val.status == -2 do failCase s!"post {u}/{z}"
  for r in [⟨(4096-u : Nat)+1,tail⟩,⟨-4096,tail⟩,⟨0,[]⟩] do
    unless (HostLive.finish obs s w a r).isNone do failCase "bad reply admitted"
  for d in [4,11] do
    let conflict := {s with tickets := [⟨4,[],d,4096,0⟩]}
    unless (HostLive.prepare p f (EchoReceive.space conflict u) EchoReceive.kind).isNone do
      failCase "ticket destination"

def main (paths : List String) : IO Unit := do
  let [file] := paths | failCase "expected echo.json"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoReceive.decode bs | failCase "decode"
  let some f := p.fns[7]? | failCase "caller"
  let some g := p.fns[29]? | failCase "callee"
  let some body := f.body | failCase "missing body"
  let some loopStmt := body[3]? | failCase "missing loop"
  let n := loopStmt.site
  let sp := loopStmt.span
  let .While a b c d outer e := loopStmt.kind | failCase "loop"
  let some span := (EchoReceive.block f).bind EchoReceive.recognize | failCase "site sequence"
  unless EchoReceive.verifyBytes bs && !EchoReceive.verifyBytes (bs ++ [0]) &&
      !EchoReceive.verify {p with fns := p.fns.set 29 {g with intrinsic := none}} do
    failCase "release bytes or signature check"
  for i in List.range 9 do
    let changed := outer.set (4+i) ⟨.Break 0,10+i,sp⟩
    let bad := body.set 3 ⟨.While a b c d changed e,n,sp⟩
    if EchoReceive.verify {p with fns := p.fns.set 7 {f with body := some bad}} then
      failCase s!"changed instruction {i}"
  for u in [0,2,4095] do
    for z in ([-4095,-1,0,1,↑(4096-u : Nat)] : List Int) do trial p f span u z
  IO.println ("Echo receive, 15 machine traces, 6 positive and 9 nonpositive, " ++
    "bad replies, ticket conflicts, changed instructions, signature and bytes rejected")
