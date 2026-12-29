import HostFlowEntry
import HostQuestionFixed
import HostReadyInputs

/-! Run the original checked sign_prefix body under the regular window
    driver. A finite script supplies contract-admitted replies, with a
    distinct second reply to detect accidental double consumption.
    The two observation values are test bytes only. -/
open Makoto.S1 Schema Raw Full HostLive
set_option autoImplicit false

open HostLive.Samples (program failCase)

private def key : Host.Bytes := [8,9]
private def domain : Host.Bytes := [4,5]
private def augmentation : Host.Bytes := [97,117,103]

private def expected (message : Host.Bytes) : HostLive.Inputs :=
  [.bytes key,.bytes (message.take 3),.scalar 3,.bytes domain,.bytes augmentation]

private def observe : Machine.Obs := fun op xs =>
  if op ≠ .blsSign then []
  else if xs = expected [1,2,3] then List.replicate 96 31
  else if xs = expected [1,2,9] then List.replicate 96 77
  else []

private def script (replies : List Host.Reply) : Machine.Tape observe := fun n a =>
  match replies[n]? with
  | some r =>
    if h : Host.Admitted observe a.call a.initial r then ⟨r,h⟩
    else Host.fallback observe a.call a.initial
  | none => Host.fallback observe a.call a.initial

private def declaration (p : Schema.Program) : IO (Func × StmtKind) := do
  let some f := p.fns[7]? | failCase "missing caller"
  let some g := p.fns[10]? | failCase "missing host declaration"
  let some [⟨k,0,_⟩,⟨.Return (some (.Copy 4)),1,_⟩] := f.body | failCase "changed body"
  let .Call (some 4) (.Fn 10) [.Shared ⟨0,[]⟩,.Shared ⟨1,[]⟩,.Value (.Const (.Int "3" .Usize)),
      .Shared ⟨2,[]⟩,.Const 2,.Mut ⟨3,[]⟩] [] := k | failCase "changed request"
  let [⟨0,.Ref⟩,⟨1,.Ref⟩,⟨2,.Ref⟩,⟨3,.RefMut⟩] := f.params | failCase "changed parameters"
  let tys : List Schema.Ty := f.locals.map (·.ty)
  let [.Slice (.Int .U8),.Slice (.Int .U8),.Slice (.Int .U8),.Slice (.Int .U8),.Int .I64] :=
    tys | failCase "changed slots"
  unless p.package == "crypto" && f.name.modName == "main" && f.name.name == "sign_prefix" &&
      f.effects.isEmpty && decide (f.ret = .Int .I64) && StaticFlow.function p f &&
      HostSignatures.accepts .BlsSign g && Constant.bytes p 2 == some [97,117,103] do
    failCase "rejected caller or host signature"
  let some projection := p.specFns[2]? | failCase "missing input projection"
  let slot := HostQuestions.Fixed.slot p .BlsSign
  unless HostQuestions.Fixed.projection .BlsSign projection &&
      (p.specFns[slot]?).isNone && HostQuestions.Fixed.symbol p slot ==
        some "Makoto.V2.Host.os_bls_sign" do failCase "wrong reserved observation"
  return (f,k)

private def invoke (p : Schema.Program) (f : Func) (k : StmtKind)
    (message : Host.Bytes) (n : Nat) (r : Host.Reply) : IO Unit := do
  let old : Host.Bytes := List.replicate n 83
  let shared := [encode key,encode message,encode domain]
  let some s := Calls.prepare p f (shared ++ [encode old]) | failCase "prepare frame"
  let some c := Raw.beginAt Raw.machine p 7 | failCase "entry"
  let budget : Raw.Budget := ⟨2,1⟩
  let m := Calls.boot f 7 s budget (fun _ => some 19)
  let w := Effects.World.finite [some 41]
  let some (_,a) := Machine.check p m k | failCase "unprepared request"
  unless Calls.shape p m && (Calls.engine.books m).isEmpty &&
      a.op == .BlsSign && a.callee == 10 && a.slot == some 3 && a.old == old && a.dst == 4 &&
      a.call.inputs == expected message do failCase "wrong observation inputs"
  -- Validate the proposed reply itself before using the total tape.
  unless decide (Host.Admitted observe a.call a.initial r) do failCase "illegal scripted reply"
  let marker : Host.Reply := ⟨-83,List.replicate 96 84⟩
  let tape := script [r,marker]
  let run := fun fuel steps => Full.drive Raw.machine (Machine.engine observe) p f
    {budget with steps} fuel c ⟨m,w,tape⟩
  let .success answer := run 2 2 | failCase "execution failed"
  let data := if n < 96 then old else r.written ++ old.drop 96
  let result := number r.status .I64
  let locals := shared ++ [encode data,result]
  let [host,returned] := answer.history | failCase "wrong execution length"
  unless answer.value == result && answer.state.ticks == 2 && answer.state.saved.isEmpty &&
      answer.choices.length == 2 && Calls.finish p answer.memory.calls result &&
      answer.memory.calls.live.store.locals == locals do failCase s!"return {n} {r.status}"
  for mem in [host,returned,answer.memory] do
    let next := (mem.tape 0 a).val
    unless next.status == marker.status && next.written == marker.written &&
        mem.calls.live.store.locals == locals && mem.calls.live.store.tickets.isEmpty &&
        mem.calls.saved.isEmpty && mem.calls.live.fid == 7 && mem.calls.live.views == [0,1,2] &&
        (Calls.engine.books mem.calls).isEmpty && Calls.shape p mem.calls &&
        mem.world.history.isEmpty && mem.world.stdout.isEmpty && mem.world.stderr.isEmpty &&
        mem.world.cursor == 0 && mem.world.input 0 == some 41 && mem.calls.input 0 == some 19 do
      failCase "changed caller state or tape position"
  -- Fuel exhaustion reports the current tick. A step-budget refusal
  -- reports the tick that the attempted instruction would have used.
  for (fuel,steps,site,ticks) in [(0,2,0,0),(1,2,1,1),(2,0,0,1),(2,1,1,2)] do
    let .rejected .limit i t := run fuel steps | failCase "expected limit"
    unless i == site && t == ticks do failCase "wrong limit location"
  for bad in [Host.Reply.mk 96 (List.replicate 96 12),⟨0,List.replicate 96 31⟩] do
    if (HostLive.step p f k observe s w bad).isSome then failCase "invalid completion"

def main (args : List String) : IO Unit := do
  let [path] := args | failCase "expected crypto.json"
  let p ← program path
  let (f,k) ← declaration p
  let mut runs := 0
  for (message,b) in [([1,2,3],31),([1,2,3,250,251],31),([1,2,9,8],77)] do
    for n in [0,95,96,97,128] do
      invoke p f k message n ⟨-4095,List.replicate 96 52⟩
      runs := runs+1
      if n ≥ 96 then
        invoke p f k message n ⟨96,List.replicate 96 b⟩
        runs := runs+1
  IO.println s!"crypto sign_prefix {runs} returns, {4*runs} budget limits, {2*runs} invalid replies"
