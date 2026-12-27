import HostFlowSelection
import HostReadyInputs

/-! Replay serve, credential and credential_size on the original TLS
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

private def output (i : Nat) : Host.Bytes :=
  (List.range 4096).map fun j => ⟨(i*43+j)%256,by omega⟩

private def alpn : Host.Bytes := bytes "h2" ++ List.replicate 253 71
private def packet : Host.Bytes := [0,17,255,46]

private structure Trial where
  mode : Nat
  tail : List (Nat × Host.Reply)
  result : Nat
  last : Nat
  steps : Nat
  fuel : Nat

private def scalar (site : Nat) (z : Int) : Nat × Host.Reply := (site,⟨z,[]⟩)

private def opening := [scalar 0 7,scalar 5 443,scalar 9 9,scalar 11 0]

private def env (ca : Int) : List (Nat × Host.Reply) :=
  opening ++ [(0,⟨ca,output 0⟩),(0,⟨2,output 1⟩),(0,⟨5,output 2⟩)]

private def anonymous := env (-2) ++ [scalar 53 0,(83,⟨2,alpn⟩)]
private def authenticated := env 3 ++ [scalar 61 0,(83,⟨2,alpn⟩)]
private def transfer := [(111,Host.Reply.mk 4 packet),scalar 116 4,scalar 118 0]

private def trials : List Trial := [
  ⟨83,[scalar 0 (-1)],20,4,5,5⟩,
  ⟨83,[scalar 0 7,scalar 5 443,scalar 9 (-1),scalar 11 0],21,19,17,19⟩,
  ⟨83,env 4097 ++ [scalar 44 0,scalar 70 (-9),scalar 72 (-9)],0,81,97,114⟩,
  ⟨84,env 3 ++ [scalar 61 (-22),scalar 70 0,scalar 72 (-9)],22,80,106,124⟩,
  ⟨83,env (-2) ++ [scalar 53 0,(83,⟨0,alpn⟩)],23,91,97,113⟩,
  ⟨83,authenticated ++ [(98,⟨-105,output 3⟩)],24,106,118,139⟩,
  ⟨83,anonymous ++ [(111,⟨2,packet⟩)],25,115,108,126⟩,
  ⟨83,anonymous ++ [(111,⟨4,packet⟩),scalar 116 3,scalar 118 0],26,126,116,136⟩,
  ⟨83,anonymous ++ transfer,0,127,117,138⟩,
  ⟨84,authenticated ++ [(98,⟨11,output 3⟩)] ++ transfer,0,127,136,162⟩]

private def envName : Nat → Host.Bytes
  | 0 => bytes "MAKOTO_TLS_CA"
  | 1 => bytes "MAKOTO_TLS_CERT"
  | _ => bytes "MAKOTO_TLS_KEY"

private def request (t : Trial) (n site : Nat) (a : HostLive.Site) : Bool :=
  let fd := Actual.scalar .I64 9
  let forever := Actual.scalar .U64 18446744073709551615
  let timeout := if t.mode == 84 then Actual.scalar .U64 0 else forever
  let proto := Actual.shared ([2,104,50,8] ++ bytes "http/1.1")
  let parts := [Actual.shared ((output 1).take 2),.shared ((output 2).take 5),proto,timeout]
  match site with
  | 0 => if n == 0 then a.op == .Listen && a.actuals ==
      [.shared (bytes "127.0.0.1"),.scalar .Usize 9,.scalar .U16 0,.scalar .U32 1]
    else a.op == .EnvGet && a.actuals == [.shared (envName (n-4)),.buffer 1 (List.replicate 4096 0)]
  | 5 => a.op == .LocalPort && a.actuals == [.scalar .I64 7]
  | 9 => a.op == .Accept && a.actuals == [.scalar .I64 7,forever]
  | 11 => a.op == .NetClose && a.actuals == [.scalar .I64 7]
  | 44 | 72 | 118 => a.op == .NetClose && a.actuals == [fd]
  | 53 => a.op == .TlsServerNoClientAuth && a.actuals == fd::parts
  | 61 => a.op == .TlsServer && a.actuals == fd::.shared ((output 0).take 3)::parts
  | 70 => a.op == .Send && a.actuals == [fd,.shared (bytes "x"),.scalar .Usize 0,
      .scalar .Usize 1,.scalar .U64 0]
  | 83 => a.op == .TlsAlpn && a.actuals == [fd,.buffer 61 (List.replicate 255 0)]
  | 98 => a.op == .TlsPeerDer && a.actuals == [fd,.buffer 71 (List.replicate 4096 0)]
  | 111 => a.op == .Recv && a.actuals == [fd,.buffer 80 (List.replicate 4 0),
      .scalar .Usize 0,.scalar .Usize 4,forever]
  | 116 => a.op == .Send && a.actuals == [fd,.shared packet,.scalar .Usize 0,.scalar .Usize 4,forever]
  | _ => false

private def inspectHost (p : Schema.Program) (t : Trial) (n : Nat) (stmt : Stmt)
    (before after : Machine.Memory obs) : IO Unit := do
  let some (site,r) := t.tail[n]? | failCase "extra host request"
  let some (_,a) := Machine.check p before.calls stmt.kind | failCase "unchecked request"
  let actual := (before.tape 0 a).val
  unless site == stmt.site && request t n site a && decide (Host.Admitted obs a.call a.initial r) &&
      actual.status == r.status && actual.written == r.written &&
      after.calls.live.store.locals[a.dst]? == some (number r.status .I64) do
    failCase s!"unexpected request or reply at site {site}"
  if let some j := a.slot then
    unless after.calls.live.store.locals[j]? == some (encode r.written) do failCase "writeback"
  if a.op == .EnvGet then
    let [up] := before.calls.saved | failCase "suspended serve"
    let j := n-4
    let child := before.calls.live
    unless up.fid == 8 && child.fid == 6 && child.views == [0] &&
        child.back == [(1,some ⟨13+j,[]⟩)] && child.dst == some (16+2*j) &&
        up.store.locals[13+j]? == some (.node .array (List.replicate 4096 empty)) do
      failCase "credential loan"
  else
    unless before.calls.live.fid == 8 && before.calls.saved.isEmpty do failCase "caller"
  for bad in [Host.Reply.mk (-4096) r.written,⟨r.status,0::r.written⟩] do
    if (HostLive.finish obs before.calls.live.store before.world a bad).isSome then
      failCase "invalid reply"

private def console (t : Trial) (stmt : Stmt) (out : Calls.Output) (s : Store) : Bool :=
  match stmt.site, out.event s with
  | 7,some (.inr (.Int .I64,v)) => v == number 443 .I64
  | 8,some (.inl ns) | 67,some (.inl ns) => ns == [10]
  | 66,some (.inr (.Int .I64,v)) => v == number (if t.last == 81 || t.last == 80 then -22 else 0) .I64
  | 94,some (.inl ns) => ns == [104,50]
  | 109,some (.inl ns) => ns == ((output 3).take 11).map Fin.val
  | _,_ => false

private def inspect (p : Schema.Program) (t : Trial) (b : Budget) (c : Config Window)
    (initial : Machine.Memory obs) (out : Full.Answer Window (Machine.Memory obs) Full.Value) : IO Unit := do
  let mut z := c
  let mut s := initial
  let mut hosts := 0
  let mut events := []
  let mut helpers := 0
  let mut restored := 0
  for advice in out.choices, u in out.history do
    unless z.live.fid == s.calls.live.fid && z.saved.map (·.fid) == s.calls.saved.map (·.fid) do
      failCase "stack alignment"
    if let .block w :: _ := z.live.stack then
      if let some (stmt,_) := machine.fetch w then
        if Machine.marked p stmt.kind then
          inspectHost p t hosts stmt s u
          hosts := hosts+1
        if let .Call none (.Fn k) args ghosts := stmt.kind then
          let some evt := Calls.printSite p none k args ghosts | failCase "console site"
          unless z.live.fid == 8 && console t stmt evt s.calls.live.store do failCase "console event"
          events := events ++ [stmt.site]
    if s.calls.live.fid == 6 && u.calls.live.fid == 5 then
      let some (_,r) := t.tail[4+helpers]? | failCase "extra size call"
      unless u.calls.saved.map (·.fid) == [6,8] && u.calls.room == 0 &&
          u.calls.live.store.locals == [number r.status .I64,number 4096 .Usize] ++ List.replicate 5 empty do
        failCase "size arguments"
      helpers := helpers+1
    if s.calls.live.fid == 6 && u.calls.live.fid == 8 then
      let some (_,r) := t.tail[4+restored]? | failCase "extra return"
      let size := if r.status == -2 then 0 else if r.status > 4096 then -22 else r.status
      unless u.calls.live.store.locals[13+restored]? == some (encode r.written) &&
          u.calls.live.store.locals[16+2*restored]? == some (number size .I64) &&
          u.calls.room == 2 && u.calls.saved.isEmpty do failCase "loan return"
      restored := restored+1
    z := (Raw.step machine p b advice z).state
    s := u
  let expected := if t.last == 4 then [] else if t.last == 19 then [7,8]
    else [7,8,66,67] ++ (if t.last > 91 then [94] else []) ++
      (if t.last == 127 && t.mode == 84 then [109] else [])
  unless hosts == t.tail.length && helpers == (if t.last < 20 then 0 else 3) && restored == helpers &&
      events == expected && z.ticks == t.steps do failCase "incomplete trace"

private def runCase (p : Schema.Program) (f : Func) (t : Trial) : IO Unit := do
  let some s := Calls.prepare p f [number t.mode .U8] | failCase "arguments"
  let some c := Raw.beginAt machine p 8 | failCase "control"
  let initial := fun b => Machine.Memory.mk (Calls.boot f 8 s b) (Effects.World.finite []) (tape (t.tail.map (·.2)))
  let run := fun (steps fuel depth : Nat) =>
    let b : Budget := ⟨steps,depth⟩
    drive machine (Machine.engine obs) p f b fuel c (initial b)
  let depth := if t.last < 20 then 1 else 3
  let b : Budget := ⟨t.steps,depth⟩
  let .success out := run t.steps t.fuel depth | failCase "exact budget"
  let m := out.memory.calls
  let effects : List Makoto.S1.Effect := t.tail.zipIdx.map fun ((site,_),i) => if site == 0 && i != 0 then .env else .net
  unless out.value == number t.result .U8 && out.memory.world.history == effects &&
      out.memory.world.stdout.isEmpty && out.memory.world.stderr.isEmpty &&
      out.state.ticks == t.steps && out.history.length == t.fuel && out.choices.length == t.fuel &&
      m.live.fid == 8 && m.saved.isEmpty && m.room == depth-1 && Calls.finish p m out.value do
    failCase s!"serve result at site {t.last}"
  inspect p t b c (initial b) out
  let .rejected .limit i n := run (t.steps-1) t.fuel depth | failCase "steps"
  let .rejected .limit j u := run t.steps (t.fuel-1) depth | failCase "fuel"
  unless i == t.last && j == t.last && n == t.steps && u+1 == t.steps do failCase "limit point"
  if depth == 3 then
    let .rejected .limit 23 21 := run t.steps t.fuel 1 | failCase "credential depth"
    let .rejected .limit 3 25 := run t.steps t.fuel 2 | failCase "credential_size depth"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected tls.json"
  let p ← program path
  let some f := p.fns[8]? | failCase "missing serve"
  unless p.package == "tls" && f.name.name == "serve" && selection p [8,6,5] &&
      (match f.params with | [⟨0,.Value⟩] => true | _ => false) && decide (f.ret = .Int .U8) do
    failCase "selection or signature"
  for t in trials do runCase p f t
  IO.println ("TLS serve, 10 exact returns, 24 credential loans, 24 size calls, 91 host replies, " ++
    "40 projected events, 20 short budgets, 16 depth limits and 182 invalid replies rejected")
