import HostTlsWhole
import HostReadyInputs

/-! Exercise both nested paths from the released TLS entry. Synthetic
    replies are checked by the host model. No OS service is invoked. -/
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
private def argument : Host.Bytes := name ++ List.replicate (128-name.length) 250
private def packet : Host.Bytes := [0,17,255,46]
private def alpn : Host.Bytes := bytes "h2" ++ List.replicate 253 71
private def output (j : Nat) : Host.Bytes :=
  (List.range 4096).map fun i => ⟨(43*j+i)%256,by omega⟩

private structure Trial where
  port : String
  mode : Fin 256
  tail : List (Nat × Host.Reply)
  result : Int
  last : Nat
  steps : Nat
  fuel : Nat
  depths : List (Nat × Nat)
  prints : List Nat

private def scalar (site : Nat) (z : Int) : Nat × Host.Reply := (site,⟨z,[]⟩)
private def env (ca : Int) : List (Nat × Host.Reply) :=
  [(0,⟨ca,output 0⟩),(0,⟨2,output 1⟩),(0,⟨5,output 2⟩)]

private def Trial.requests (t : Trial) : List (Nat × Host.Reply) :=
  [(3,⟨5,bytes t.port⟩),(5,⟨1,[t.mode]⟩),(7,⟨name.length,argument⟩)] ++ t.tail

private def trials : List Trial := [
  ⟨"00443",84,[scalar 88 7] ++ env 3 ++ [scalar 51 0,scalar 115 (-9),(121,⟨-105,[77]⟩),
    (133,⟨5,output 3⟩),(146,⟨2,alpn⟩),scalar 158 4,(164,⟨4,packet⟩),scalar 170 0,scalar 172 0],
      0,181,216,256,[(97,77),(13,85),(3,89)],[99,100,144,157,169]⟩,
  ⟨"00000",83,[scalar 0 7,scalar 5 443,scalar 9 9,scalar 11 0] ++ env (-2) ++
    [scalar 53 0,(83,⟨2,alpn⟩),(111,⟨4,packet⟩),scalar 116 4,scalar 118 0],
      0,55,165,194,[(54,47),(23,68),(3,72)],[7,8,66,67,94]⟩,
  ⟨"00443",86,[scalar 88 7,scalar 8 (-71),scalar 103 (-9),scalar 105 (-9)],
      0,114,99,114,[(97,77)],[99,100]⟩,
  ⟨"00443",67,[scalar 88 7,scalar 3 0,scalar 115 (-9),(121,⟨-105,[76]⟩)],
      6,131,102,117,[(97,77)],[99,100]⟩,
  ⟨"65536",86,[],2,86,62,72,[],[]⟩]

private def forever := Actual.scalar .U64 18446744073709551615
private def fd := Actual.scalar .I64 7
private def addr := Actual.shared (bytes "127.0.0.1")
private def proto := Actual.shared ([2,104,50,8] ++ bytes "http/1.1")

private def expected (op : HostOp) (args : List Actual) (a : HostLive.Site) :=
  a.op == op && a.actuals == args

private def request (n fid site : Nat) (a : HostLive.Site) : Bool :=
  let peer := Actual.scalar .I64 9
  let common := [fd,Actual.shared name,Actual.scalar .Usize name.length]
  let credentials := [Actual.shared ((output 1).take 2),Actual.shared ((output 2).take 5),proto]
  match fid,site with
  | 9,3 => expected .Arg [.scalar .Usize 1,.buffer 0 (List.replicate 5 0)] a
  | 9,5 => expected .Arg [.scalar .Usize 2,.buffer 1 [0]] a
  | 9,7 => expected .Arg [.scalar .Usize 3,.buffer 2 (List.replicate 128 0)] a
  | 9,88 => expected .Connect [addr,.scalar .Usize 9,.scalar .U16 443,.scalar .U32 5000] a
  | 9,103 => expected .Send [fd,.shared (bytes "x"),.scalar .Usize 0,.scalar .Usize 1,.scalar .U64 0] a
  | 9,105 | 9,172 | 8,11 => expected .NetClose [fd] a
  | 9,115 => expected .TlsVerified [fd,.shared (bytes "localhost"),.scalar .Usize 9,
      .shared (bytes "h2"),.scalar .Usize 2] a
  | 9,121 => expected .TlsPeerDer [fd,.buffer 87 [77]] a
  | 9,133 => expected .TlsPeerDer [fd,.buffer 95 (List.replicate 4096 0)] a
  | 9,146 => expected .TlsAlpn [fd,.buffer 104 (List.replicate 255 0)] a
  | 9,158 => expected .Send [fd,.shared (bytes "!ping!"),.scalar .Usize 1,.scalar .Usize 4,forever] a
  | 9,164 => expected .Recv [fd,.buffer 116 (List.replicate 6 33),.scalar .Usize 1,.scalar .Usize 4,forever] a
  | 9,170 => expected .Shutdown [fd,.scalar .U8 1] a
  | 8,0 => expected .Listen [addr,.scalar .Usize 9,.scalar .U16 0,.scalar .U32 1] a
  | 8,5 => expected .LocalPort [fd] a
  | 8,9 => expected .Accept [fd,forever] a
  | 8,53 => expected .TlsServerNoClientAuth ([peer] ++ credentials ++ [forever]) a
  | 8,83 => expected .TlsAlpn [peer,.buffer 61 (List.replicate 255 0)] a
  | 8,111 => expected .Recv [peer,.buffer 80 (List.replicate 4 0),.scalar .Usize 0,.scalar .Usize 4,forever] a
  | 8,116 => expected .Send [peer,.shared packet,.scalar .Usize 0,.scalar .Usize 4,forever] a
  | 8,118 => expected .NetClose [peer] a
  | 7,3 => expected .TlsConnect (common ++ [.shared (bytes "h2"),.scalar .Usize 2]) a
  | 7,8 => expected .TlsVerified (common ++ [.shared (bytes "h2"),.scalar .Usize 2]) a
  | 7,51 => expected .TlsClient (common ++ [.shared ((output 0).take 3)] ++ credentials ++ [.scalar .U64 0]) a
  | 6,0 =>
    let key := match n with
      | 4 | 7 => "MAKOTO_TLS_CA"
      | 5 | 8 => "MAKOTO_TLS_CERT"
      | _ => "MAKOTO_TLS_KEY"
    expected .EnvGet [.shared (bytes key),.buffer 1 (List.replicate 4096 0)] a
  | _,_ => false

private def inspectHost (p : Schema.Program) (t : Trial) (n : Nat) (stmt : Stmt)
    (before after : Machine.Memory obs) : IO Unit := do
  let some (site,r) := t.requests[n]? | failCase "extra host request"
  let some (_,a) := Machine.check p before.calls stmt.kind | failCase "unchecked request"
  let fid := before.calls.live.fid
  let actual := (before.tape 0 a).val
  let effect := if a.op == .Arg || a.op == .EnvGet then Makoto.S1.Effect.env else .net
  unless site == stmt.site && request n fid site a && decide (Host.Admitted obs a.call a.initial r) &&
      actual.status == r.status && actual.written == r.written &&
      after.calls.live.store.locals[a.dst]? == some (number r.status .I64) &&
      after.world.history == before.world.history ++ [effect] do
    failCase s!"request or reply mismatch at {fid}/{site}"
  if let some j := a.slot then
    let buf := if fid == 9 && site == 164 then 33::packet ++ [33] else r.written
    unless after.calls.live.store.locals[j]? == some (encode buf) do failCase "buffer writeback"
  for bad in [Host.Reply.mk (-4096) r.written,⟨r.status,0::r.written⟩] do
    if (HostLive.finish obs before.calls.live.store before.world a bad).isSome then
      failCase "accepted invalid reply"

private def status (t : Trial) : Int := if t.mode == 86 then -71 else 0

private def printed (t : Trial) (fid site : Nat) (o : Calls.Output) (s : Store) : Bool :=
  match fid,site,o.event s with
  | 9,99,some (.inr (.Int .I64,v)) => v == number (status t) .I64
  | 8,7,some (.inr (.Int .I64,v)) => v == number 443 .I64
  | 8,66,some (.inr (.Int .I64,v)) => v == number 0 .I64
  | 9,100,some (.inl ns) | 8,8,some (.inl ns) | 8,67,some (.inl ns) => ns == [10]
  | 9,144,some (.inl ns) => ns == ((output 3).take 5).map Fin.val
  | 9,157,some (.inl ns) | 8,94,some (.inl ns) => ns == [104,50]
  | 9,169,some (.inl ns) => ns == [33,0,17,255,46,33]
  | _,_,_ => false

private def stack (t : Trial) (s : Calls.State) : Bool :=
  let f := s.live
  let chain := s.saved.map (·.fid)
  let branch := if t.mode == 83 then 8 else 7
  match f.fid with
  | 9 => chain.isEmpty && f.views.isEmpty && f.back.isEmpty
  | 8 => chain == [9] && f.views.isEmpty && f.dst == some 37
  | 7 => chain == [9] && f.views == [2] && f.dst == some 74
  | 6 => chain == [branch,9] && f.views == [0]
  | 5 => chain == [6,branch,9] && f.views.isEmpty
  | _ => false

private def inspect (p : Schema.Program) (t : Trial) (b : Budget) (c : Config Window)
    (initial : Machine.Memory obs) (out : Full.Answer Window (Machine.Memory obs) Full.Value) : IO Unit := do
  let mut z := c
  let mut s := initial
  let mut hosts := 0
  let mut events := []
  let mut calls := []
  let mut returns := 0
  for advice in out.choices, u in out.history do
    unless z.live.fid == s.calls.live.fid && z.saved.map (·.fid) == s.calls.saved.map (·.fid) &&
        stack t s.calls && s.calls.room + s.calls.saved.length + 1 == b.depth do
      failCase "stack alignment"
    if let .block w :: _ := z.live.stack then
      if let some (stmt,_) := machine.fetch w then
        if Machine.marked p stmt.kind then
          inspectHost p t hosts stmt s u
          hosts := hosts+1
        if let .Call none (.Fn k) args ghosts := stmt.kind then
          let some o := Calls.printSite p none k args ghosts | failCase "console site"
          unless printed t z.live.fid stmt.site o s.calls.live.store do failCase "console payload"
          events := events ++ [stmt.site]
    let old := s.calls.live
    let next := u.calls.live
    if old.fid != next.fid && next.fid < old.fid then
      calls := calls ++ [next.fid]
      if old.fid == 9 then
        let vs := if next.fid == 8 then [number t.mode.val .U8]
          else [number 7 .I64,number t.mode.val .U8,encode name]
        unless next.store.locals.take vs.length == vs &&
            old.store.locals[2]? == some (encode argument) do failCase "entry argument handoff"
    if old.fid != 9 && next.fid == 9 then
      let dst := if old.fid == 8 then 37 else 74
      let value := if old.fid == 8 then number 0 .U8 else number (status t) .I64
      unless next.store.locals[dst]? == some value && next.store.locals[2]? == some (encode argument) &&
          u.calls.saved.isEmpty && u.calls.room+1 == b.depth do failCase "entry restoration"
      returns := returns+1
    z := (Raw.step machine p b advice z).state
    s := u
  let expected := if t.last == 86 then [] else if t.last == 55 then [8,6,5,6,5,6,5]
    else if t.last == 181 then [7,6,5,6,5,6,5] else [7]
  unless events == t.prints && calls == expected && returns == (if expected.isEmpty then 0 else 1) &&
      hosts == t.requests.length && out.memory.world.history.length == hosts &&
      z.ticks == t.steps do failCase "incomplete trace"

private def runCase (p : Schema.Program) (f : Func) (t : Trial) : IO Unit := do
  let some s := Calls.prepare p f [] | failCase "arguments"
  let some c := Raw.beginAt machine p 9 | failCase "control"
  let initial := fun b => Machine.Memory.mk (Calls.boot f 9 s b) (Effects.World.finite []) (tape (t.requests.map (·.2)))
  let run := fun (steps fuel depth : Nat) =>
    let b : Budget := ⟨steps,depth⟩
    drive machine (Machine.engine obs) p f b fuel c (initial b)
  let depth := t.depths.length+1
  let b : Budget := ⟨t.steps,depth⟩
  let .success out := run t.steps t.fuel depth | failCase "exact budget"
  let m := out.memory.calls
  unless out.value == number t.result .U8 && out.state.ticks == t.steps &&
      out.history.length == t.fuel && out.choices.length == t.fuel &&
      out.memory.world.stdout.isEmpty && out.memory.world.stderr.isEmpty &&
      m.live.fid == 9 && m.saved.isEmpty && m.room == depth-1 && Calls.finish p m out.value do
    failCase s!"entry result in mode {t.mode}"
  inspect p t b c (initial b) out
  let .rejected .limit i n := run (t.steps-1) t.fuel depth | failCase "steps"
  let .rejected .limit j u := run t.steps (t.fuel-1) depth | failCase "fuel"
  unless i == t.last && j == t.last && n == t.steps && u+1 == t.steps do failCase "limit point"
  for ((site,ticks),d) in t.depths.zipIdx do
    let .rejected .limit k v := run t.steps t.fuel (d+1) | failCase "short stack"
    unless k == site && v == ticks do failCase s!"depth {d+1} reached {k}/{v}"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected tls.json"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless TlsWhole.verify bs && !TlsWhole.verify (bs ++ [0]) do failCase "TLS whole certificate"
  let p ← program path
  let some f := p.fns[9]? | failCase "missing entry"
  unless p.package == "tls" && f.name.name == "main" && p.entry == some 9 &&
      selection p [9,8,7,6,5] && f.params.isEmpty && decide (f.ret = .Int .U8) do
    failCase "selection or signature"
  for t in trials do runCase p f t
  let hosts := (trials.map (fun t => t.requests.length)).sum
  let events := (trials.map (fun t => t.prints.length)).sum
  let depths := (trials.map (fun t => t.depths.length)).sum
  IO.println (s!"TLS main, {trials.length} exact returns, {hosts} host replies, {events} projected events, " ++
    s!"{2*trials.length} short budgets, {depths} depth limits and {2*hosts} invalid replies rejected")
