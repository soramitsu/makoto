import HostFlowBytes
import HostReadyInputs

/-! Execute Echo's original send_all loop on an admitted reply tape.
    The mutable progress record is a caller-owned external loan.
    A fresh request is checked at every network effect in the history. -/
open Makoto.S1 Schema Raw Full HostLive
open HostLive.Samples (program failCase gather)
set_option autoImplicit false

private def observe : Machine.Obs := fun _ _ => []

private def script (statuses : List Int) : Machine.Tape observe := fun n a =>
  let r : Host.Reply := ⟨statuses[n]?.getD (-83),[]⟩
  if h : Host.Admitted observe a.call a.initial r then ⟨r,h⟩
  else Host.fallback observe a.call a.initial

private def progressRecord (attempts acknowledged : Nat) (last : Int) : Full.Value :=
  .node (.record 0) [number attempts .Usize,number acknowledged .Usize,number last .I64]

/-- A positive check packages the theorem about the exact function
    in this program for every admissible entry and reply stream. -/
private def checked (p : Schema.Program) :
    Option {f : Func // p.fns[5]? = some f ∧ StaticFlow.Protected p 5 f} :=
  match atSlot : p.fns[5]? with
  | none => none
  | some f => if good : StaticFlow.function p f then
      some ⟨f,rfl,StaticFlow.protectedEntry good atSlot⟩ else none

private def declaration (p : Schema.Program) : IO (Func × StmtKind) := do
  let some ⟨f,_⟩ := checked p | failCase "missing or unchecked send_all"
  let some g := p.fns[30]? | failCase "missing send declaration"
  let some body := f.body | failCase "missing send_all body"
  let [⟨0,.Value⟩,⟨1,.Ref⟩,⟨2,.Value⟩,⟨3,.RefMut⟩] := f.params | failCase "changed loans"
  let tys : List Schema.Ty := (f.locals.take 4).map (·.ty)
  let [.Int .I64,.Slice (.Int .U8),.Int .Usize,.Struct 0] :=
    tys | failCase "changed input types"
  let [⟨k,4,_⟩] := (gather body).filter fun x => match x.kind with
      | .Call .. => true
      | _ => false
    | failCase "changed host sites"
  let .Call (some 7) (.Fn 30) [.Value (.Copy 0),.Shared ⟨1,[]⟩,.Value (.Copy 4),
      .Value (.Copy 6),.Value (.Const (.Int "18446744073709551615" .U64))] [] := k
    | failCase "changed send request"
  unless p.package == "echo" && f.name.modName == "main" && f.name.name == "send_all" &&
      decide (f.ret = .Int .Usize) && HostSignatures.accepts .Send g do
    failCase "unchecked function or host signature"
  if StaticFlow.function p {f with effects := []} ||
      StaticFlow.function {p with fns := p.fns.set 30 {g with ret := .Int .U32}} f ||
      StaticFlow.function p {f with params := f.params.set 3 ⟨3,.Ref⟩} then
    failCase "accepted wrong effects, host signature or progress permission"
  return (f,k)

private def message : Host.Bytes := [17,0,250,42,99,100,255]
private def fields (n : Nat) := [number 23 .I64,encode message,number n .Usize]

private def request (p : Schema.Program) (f : Func) (k : StmtKind)
    (before after : Machine.Memory observe) (n offset : Nat) (reply next : Int) : IO Unit := do
  let some (_,a) := Machine.check p before.calls k | failCase "unprepared Send"
  let expected : List Actual :=
    [.scalar .I64 23,.shared message,.scalar .Usize offset,.scalar .Usize (n-offset : Nat),
      .scalar .U64 18446744073709551615]
  unless offset < n && a.op == .Send && a.dst == 7 && a.callee == 30 && a.old.isEmpty &&
      a.slot.isNone && a.actuals == expected && a.call.n == n-offset do
    failCase "wrong Send request"
  let r := (before.tape 0 a).val
  unless (after.tape 0 a).val.status == next do failCase "wrong tape position"
  unless r.status == reply && r.written.isEmpty && decide (Host.Admitted observe a.call a.initial r) &&
      after.calls.live.store.locals[7]? == some (number reply .I64) do failCase "unapplied reply"
  for bad in [Host.Reply.mk (a.call.n+1 : Nat) [],⟨-4096,[]⟩,⟨0,[1]⟩] do
    if (HostLive.step p f k observe before.calls.live.store before.world bad).isSome then
      failCase "invalid Send reply"

private def invoke (p : Schema.Program) (f : Func) (k : StmtKind)
    (n : Nat) (replies : List Int) (sent : Nat) : IO Unit := do
  let some s := Calls.prepare p f (fields n ++ [progressRecord 0 0 0]) | failCase "prepare"
  let some c := Raw.beginAt Raw.machine p 5 | failCase "entry"
  let complete := sent == n
  let rounds := replies.length - (if complete then 0 else 1)
  let ticks := 15*rounds + (if complete then 5 else 14)
  let fuel := 20*rounds + (if complete then 7 else 16)
  let site := if complete then 17 else 12
  let initial := fun b => Machine.Memory.mk (Calls.boot f 5 s b (fun _ => some 19))
    (Effects.World.finite [some 41]) (script replies)
  let run := fun budget steps =>
    let b := Raw.Budget.mk steps 1
    Full.drive Raw.machine (Machine.engine observe) p f b budget c (initial b)
  let .success answer := run fuel ticks | failCase s!"execution failed {n} {replies}"
  unless answer.choices.length == fuel && answer.history.length == fuel && answer.state.ticks == ticks &&
      answer.value == number sent .Usize && answer.state.saved.isEmpty &&
      Calls.finish p answer.memory.calls answer.value do failCase "send_all return"
  let mut prev := initial ⟨ticks,1⟩
  let mut attempts := 0
  let mut offset := 0
  let mut last : Int := 0
  for mem in answer.history do
    if mem.world.history.length != attempts then
      let some reply := replies[attempts]? | failCase "extra Send"
      unless prev.calls.live.store.locals[3]? == some (progressRecord attempts offset last) do
        failCase "incorrect progress before next Send"
      request p f k prev mem n offset reply (replies[attempts+1]?.getD (-83))
      attempts := attempts+1
      offset := offset + reply.toNat
      last := reply
    unless mem.world.history == List.replicate attempts Effect.net &&
        mem.world.stdout.isEmpty && mem.world.stderr.isEmpty && mem.world.cursor == 0 &&
        mem.world.input 0 == some 41 && mem.calls.input 0 == some 19 && mem.calls.saved.isEmpty &&
        mem.calls.live.fid == 5 && mem.calls.live.views == [1] && mem.calls.live.back.map Prod.fst == [3] &&
        (Calls.engine.books mem.calls).isEmpty && Calls.shape p mem.calls &&
        mem.calls.live.store.locals.take 3 == fields n do failCase "changed frame, effects or input"
    prev := mem
  unless attempts == replies.length && offset == sent &&
      answer.memory.calls.live.store.locals[3]? == some (progressRecord attempts sent last) &&
      answer.memory.world.history == List.replicate attempts Effect.net do failCase "final progress"
  for (enough,steps,position,count) in
      [(0,ticks,0,0),(fuel,0,0,1),(fuel-1,ticks,site,ticks-1),(fuel,ticks-1,site,ticks)] do
    let .rejected .limit i t := run enough steps | failCase "expected a limit"
    unless i == position && t == count do failCase "wrong stop site or tick count"

/-- An initially full attempts counter is well typed. Incrementing it
    after an admitted reply must report the language overflow fault. -/
private def overflowCase (p : Schema.Program) (f : Func) : IO Unit := do
  let some s := Calls.prepare p f (fields 1 ++ [progressRecord (2^64-1) 0 0]) | failCase "counter seed"
  let some c := Raw.beginAt Raw.machine p 5 | failCase "entry"
  let b : Raw.Budget := ⟨9,1⟩
  let m := Calls.boot f 5 s b
  let .rejected .overflow 7 9 := Full.drive Raw.machine (Machine.engine observe) p f b 24 c
      ⟨m,Effects.World.finite [],script [1]⟩ | failCase "wrong counter fault"

def main (args : List String) : IO Unit := do
  let [path] := args | failCase "expected echo.json"
  let p ← program path
  let (f,k) ← declaration p
  let scenarios : List (Nat × List Int × Nat) :=
    [(0,[],0),(5,[5],5),(5,[2,1,2],5),(5,[1,1,1,1,1],5),(5,[0],0),
     (5,[-1],0),(5,[2,0],2),(5,[2,-4095],2),(7,[3,4],7)]
  let mut sends := 0
  for (n,replies,sent) in scenarios do
    invoke p f k n replies sent
    sends := sends + replies.length
  overflowCase p f
  IO.println s!"echo send_all {scenarios.length} returns, {sends} sends, {4*scenarios.length} limits, {3*sends} invalid replies, 3 static controls, 1 counter overflow"
