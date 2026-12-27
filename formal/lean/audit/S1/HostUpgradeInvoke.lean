import HostFlowSelection
import HostReadyInputs

/-! Replay upgrade, credential and credential_size on the original TLS
    program using synthetic host replies and no network or environment. -/
open Makoto.S1 Schema Raw Full HostLive HostLive.Samples StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def obs : Machine.Obs := fun _ _ => []

private def tape (xs : List Host.Reply) : Machine.Tape obs := fun i a =>
  let r := xs[i]?.getD ⟨-83,[]⟩
  if ok : Host.Admitted obs a.call a.initial r then ⟨r,ok⟩
  else Host.fallback obs a.call a.initial

private def bytes (x : String) := x.toUTF8.data.toList.map UInt8.toFin

private def name : Host.Bytes := bytes "example.test"

private def output (i : Nat) : Host.Bytes :=
  (List.range 4096).map fun j => ⟨(i*43+j)%256,by omega⟩

private structure Trial where
  mode : Nat
  env : List Int
  status : Int
  result : Int
  steps : Nat
  fuel : Nat
  last : Nat

private def trials : List Trial := [
  ⟨67,[],0,0,5,5,4⟩, ⟨86,[],-1,-1,7,8,9⟩,
  ⟨65,[3,-2,-2],0,0,58,66,38⟩, ⟨84,[1,2,3],0,0,78,94,52⟩,
  ⟨77,[4096,4096,4096],-4095,-4095,78,94,52⟩,
  ⟨77,[0,-2,-2],0,-22,50,56,31⟩, ⟨77,[-2,4097,-2],-1,-22,53,59,31⟩,
  ⟨77,[-2,-2,-1],0,-22,52,58,31⟩]

private def envName : Nat → Host.Bytes
  | 0 => bytes "MAKOTO_TLS_CA"
  | 1 => bytes "MAKOTO_TLS_CERT"
  | _ => bytes "MAKOTO_TLS_KEY"

private def size (z : Int) : Int :=
  if z == -2 then 0 else if z ≤ 0 || z > 4096 then -22 else z

private def network (t : Trial) (a : HostLive.Site) (site : Nat) : Bool :=
  let fd := Actual.scalar .I64 7
  let common := [fd,.shared name,.scalar .Usize name.length]
  let maxTime : Int := 18446744073709551615
  if t.last == 31 then
    site == 29 && a.op == .NetClose && a.callee == 16 && a.dst == 23 && a.actuals == [fd]
  else if t.mode == 67 || t.mode == 86 then
    (if t.mode == 67 then site == 3 && a.op == .TlsConnect && a.callee == 22 && a.dst == 5
     else site == 8 && a.op == .TlsVerified && a.callee == 26 && a.dst == 8) &&
    a.actuals == common ++ [.shared (bytes "h2"),.scalar .Usize 2]
  else if t.mode == 65 then
    site == 37 && a.op == .TlsClient && a.callee == 21 && a.dst == 30 &&
    a.actuals == common ++ [.shared ((output 0).take 3),.shared [],.shared [],
      .shared [3,104,50],.scalar .U64 maxTime]
  else
    let parts := t.env.zipIdx.map fun (z,i) => Actual.shared ((output i).take (size z).toNat)
    site == 51 && a.op == .TlsClient && a.callee == 21 && a.dst == 44 &&
    a.actuals == common ++ parts ++ [.shared ([2,104,50,8] ++ bytes "http/1.1"),
      .scalar .U64 (if t.mode == 84 then 0 else maxTime)]

private def inspectHost (p : Schema.Program) (t : Trial) (n : Nat) (r : Host.Reply)
    (stmt : Stmt) (before after : Machine.Memory obs) : IO Unit := do
  let some (_,a) := Machine.check p before.calls stmt.kind | failCase "request"
  let actual := (before.tape 0 a).val
  unless decide (Host.Admitted obs a.call a.initial r) && actual.status == r.status &&
      actual.written == r.written && after.calls.live.store.locals[a.dst]? == some (number r.status .I64)
      do failCase "host reply"
  if n < t.env.length then
    let [up] := before.calls.saved | failCase "missing suspended upgrade"
    let old : Host.Bytes := List.replicate 4096 0
    let child := before.calls.live
    unless up.fid == 7 && up.views == [2] && child.fid == 6 && child.views == [0] &&
        child.back == [(1,some ⟨9+n,[]⟩)] && child.dst == some (12+2*n) &&
        up.store.locals[9+n]? == some (.node .array (List.replicate 4096 empty)) &&
        a.op == .EnvGet && a.callee == 13 && stmt.site == 0 && a.slot == some 1 && a.dst == 2 &&
        a.actuals == [.shared (envName n),.buffer 1 old] &&
        after.calls.live.store.locals[1]? == some (encode r.written) do
      failCase "suspended loan or environment output"
  else
    unless before.calls.live.fid == 7 && before.calls.saved.isEmpty && a.slot.isNone &&
        network t a stmt.site do failCase s!"wrong network arguments in mode {t.mode}"
  let wrong : Host.Reply := if n < t.env.length then ⟨r.status,r.written.drop 1⟩ else ⟨1,[]⟩
  for bad in [wrong,⟨-4096,r.written⟩] do
    if (HostLive.finish obs before.calls.live.store before.world a bad).isSome then
      failCase "invalid reply"

private def inspect (p : Schema.Program) (t : Trial) (replies : List Host.Reply)
    (b : Budget) (c : Config Window) (initial : Machine.Memory obs)
    (out : Full.Answer Window (Machine.Memory obs) Full.Value) : IO Unit := do
  let mut z := c
  let mut s := initial
  let mut hosts := 0
  let mut helpers := 0
  let mut restored := 0
  for advice in out.choices, u in out.history do
    unless z.live.fid == s.calls.live.fid && z.saved.map (·.fid) == s.calls.saved.map (·.fid) do
      failCase "stack alignment"
    if let .block w :: _ := z.live.stack then
      if let some (stmt,_) := machine.fetch w then
        if Machine.marked p stmt.kind then
          let some reply := replies[hosts]? | failCase "extra host request"
          inspectHost p t hosts reply stmt s u
          hosts := hosts+1
    if s.calls.live.fid == 6 && u.calls.live.fid == 5 then
      let some status := t.env[helpers]? | failCase "extra credential_size"
      unless u.calls.saved.map (·.fid) == [6,7] && u.calls.room == 0 &&
          u.calls.live.store.locals == [number status .I64,number 4096 .Usize] ++ List.replicate 5 empty do
        failCase "credential_size inputs"
      helpers := helpers+1
    if s.calls.live.fid == 6 && u.calls.live.fid == 7 then
      let some status := t.env[restored]? | failCase "extra loan return"
      unless u.calls.live.store.locals[restored+9]? == some (encode (output restored)) &&
          u.calls.live.store.locals[12+2*restored]? == some (number (size status) .I64) &&
          u.calls.live.views == [2] && u.calls.room == 2 && u.calls.saved.isEmpty do
        failCase "credential return or restored loan"
      restored := restored+1
    z := (Raw.step machine p b advice z).state
    s := u
  unless hosts == replies.length && helpers == t.env.length && restored == helpers &&
      z.ticks == t.steps do failCase "incomplete trace"

private def runCase (p : Schema.Program) (f : Func) (t : Trial) : IO Unit := do
  let env := t.env.zipIdx.map fun (z,i) => Host.Reply.mk z (output i)
  let xs := env ++ [⟨t.status,[]⟩]
  let args := [number 7 .I64,number t.mode .U8,encode name]
  let some s := Calls.prepare p f args | failCase "arguments"
  let some c := Raw.beginAt machine p 7 | failCase "control"
  let initial := fun b => Machine.Memory.mk (Calls.boot f 7 s b) (Effects.World.finite []) (tape xs)
  let run := fun (steps fuel depth : Nat) =>
    let b : Budget := ⟨steps,depth⟩
    drive machine (Machine.engine obs) p f b fuel c (initial b)
  let depth := if t.env.isEmpty then 1 else 3
  let b : Budget := ⟨t.steps,depth⟩
  let .success out := run t.steps t.fuel depth | failCase "exact budget"
  let m := out.memory.calls
  unless out.value == number t.result .I64 && out.memory.world.history == List.replicate t.env.length .env ++ [.net] &&
      out.state.ticks == t.steps && out.history.length == t.fuel && out.choices.length == t.fuel &&
      m.live.fid == 7 && m.saved.isEmpty && m.room == depth-1 && m.live.views == [2] &&
      m.live.store.locals[2]? == some (encode name) && Calls.finish p m out.value do
    failCase s!"upgrade result in mode {t.mode}"
  inspect p t xs b c (initial b) out
  let .rejected .limit i n := run (t.steps-1) t.fuel depth | failCase "steps"
  let .rejected .limit j u := run t.steps (t.fuel-1) depth | failCase "fuel"
  unless i == t.last && j == t.last && n == t.steps && u+1 == t.steps do failCase "limit point"
  unless t.env.isEmpty do
    let .rejected .limit 13 8 := run t.steps t.fuel 1 | failCase "credential depth"
    let .rejected .limit 3 12 := run t.steps t.fuel 2 | failCase "credential_size depth"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected tls.json"
  let p ← program path
  let some f := p.fns[7]? | failCase "missing upgrade"
  unless p.package == "tls" && f.name.name == "upgrade" && selection p [7,6,5] &&
      (match f.params with | [⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Ref⟩] => true | _ => false) && decide (f.ret = .Int .I64) do
    failCase "selection or signature"
  for t in trials do runCase p f t
  IO.println ("TLS upgrade, 8 exact returns, 18 credential loans, 18 size calls, 26 host replies, " ++
    "16 short budgets, 12 depth limits and 52 invalid replies rejected")
