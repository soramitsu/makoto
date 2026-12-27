import HostFlowSelection
import HostReadyInputs

/-! Start from all bodies and discard failures until stable. The search
    only proposes indices. Recheck the entire list with selection before
    measuring its host and ordinary call sites. -/
open Makoto.S1 Schema Raw Full HostLive HostLive.Samples
set_option autoImplicit false
set_option maxRecDepth 8192

private def stable (p : Schema.Program) : Nat → List Nat → Option (List Nat)
  | 0,_ => none
  | n+1,ids =>
    let next := ids.filter fun i => p.fns[i]?.any fun f => StaticFlow.accepts p f ids.contains
    if next == ids then some next else stable p n next

private def fullName (f : Func) : String := s!"{f.name.modName}::{f.name.name}"

private abbrev Edge := Nat × Nat × Nat × String × Option Schema.HostOp

private def direct (p : Schema.Program) (slots : List Nat) (f g : Func) (j : Nat) : IO Unit := do
  let label := s!"{p.package} {fullName f} to {fullName g}"
  let less := slots.erase j
  unless slots.contains j && !less.isEmpty && !StaticFlow.accepts p f less.contains &&
      !StaticFlow.selection p less do failCase s!"missing dependency {label}"
  let replace := fun (h : Func) => {p with fns := p.fns.set j h}
  let wrong := match g.params[0]? with
    | some q => {g with params := g.params.set 0 {q with mode := if q.mode == .RefMut then .Ref else .RefMut}}
    | none => {g with ret := Schema.Ty.Unit}
  for h in [{g with body := none}, {g with intrinsic := some .Println},
      wrong] do
    let bad := replace h
    if StaticFlow.accepts bad f slots.contains || StaticFlow.selection bad slots then
      failCase s!"invalid target {label}"
  -- This change leaves the caller's argument check intact. Only rechecking
  -- the callee detects that the body falls through.
  let broken := replace {g with body := some []}
  unless StaticFlow.accepts broken f slots.contains && !StaticFlow.selection broken slots do
    failCase s!"unchecked callee {label}"
  IO.println s!"direct {label}, rejected 5 changes"

/-- One ranged site is nested under a condition. Edit its actual arm. -/
private def changePrint (site : Nat) (arg : Arg) : Nat → Block → Block
  | 0,xs => xs
  | n+1,xs => xs.map fun x => match x.kind with
    | .Call dst target _ gs =>
      if x.site == site then {x with kind := .Call dst target [arg] gs} else x
    | .If c yes no => {x with kind := .If c (changePrint site arg n yes) (changePrint site arg n no)}
    | _ => x

/-- Check that each extra body still depends on the real request. -/
private def altered (p : Schema.Program) (slots : List Nat) (f : Func) (i : Nat) (code : Block) :
    IO Unit := do
  let reject := fun (bad : Func) => do
    let q := {p with fns := p.fns.set i bad}
    if StaticFlow.accepts q bad slots.contains || StaticFlow.selection q slots then
      failCase s!"changed call in {fullName f}"
  let edit := fun (site : Nat) (arg : Arg) => {f with body := some (code.map fun x =>
    match x.kind with
    | .Call dst target _ gs => if x.site == site then {x with kind := .Call dst target [arg] gs} else x
    | _ => x)}
  for x in gather code do
    let .Call none (.Fn j) [.Shared q] [] := x.kind | continue
    let some g := p.fns[j]? | failCase "missing print callee"
    let some .PrintBytes := g.intrinsic | continue
    let change := fun a => {f with body := some (changePrint x.site a (gather code).length code)}
    reject (change (.Mut q))
    if let [.Range lo hi] := q.proj then
      reject (change (.Shared ⟨q.localId,[.Range hi lo]⟩))
  match p.package,i with
  | "gate",6 =>
    reject {f with effects := []}
    reject (edit 2 (.Value (.Const (.Bytes [256]))))
  | "echo",8 | "echo",9 =>
    reject (edit 12 (.Mut ⟨0,[.Range 7 8]⟩))
    reject (edit 12 (.Shared ⟨0,[.Range 8 7]⟩))
    reject {f with body := some (code.filter (·.site != 11))}
  | "echo",11 | "echo",19 =>
    reject (edit 0 (.Const p.consts.length))
    reject (edit 0 (.Value (.Const (.Bytes [49]))))
  | "echo",12 | "echo",13 | "echo",18 =>
    reject {f with body := some (code.map fun x => match x.kind with
      | .Call dst target (.Mut r :: tail) gs =>
        {x with kind := .Call dst target (.Shared r :: tail) gs}
      | _ => x)}
  | "tls",7 =>
    let some g := p.fns[6]? | failCase "credential target"
    let some ⟨some st,_⟩ := StaticFlow.block p f slots.contains (code.takeWhile (·.site != 13))
        (Static.begin f) | failCase "credential call state"
    let some d := f.locals[9]? | failCase "output slot"
    let xs : List Arg := [.Const 1,.Mut ⟨9,[]⟩]
    let places : List Arg := [.Shared ⟨10,[]⟩,.Mut ⟨9,[]⟩]
    unless (Calls.sure p f st g xs).isNone && (StaticFlow.borrow p f st g xs).isSome &&
        (Calls.sure p f st g places).isSome &&
        decide (Calls.sure p f st g places = StaticFlow.borrow p f st g places) do
      failCase "loan rule scope"
    let change := fun (as' : List Arg) => {f with body := some (code.map fun x =>
      match x.kind with
      | .Call dst target _ gs =>
        if x.site == 13 then {x with kind := .Call dst target as' gs} else x
      | _ => x)}
    unless StaticFlow.accepts p (change places) slots.contains do failCase "separate buffers"
    reject (change [.Shared ⟨9,[]⟩,.Mut ⟨9,[]⟩])
    reject (change [.Const p.consts.length,.Mut ⟨9,[]⟩])
    reject (change [.Const 1,.Shared ⟨9,[]⟩])
    reject (change [.Const 1,.Mut ⟨0,[]⟩])
    reject {f with locals := f.locals.set 9 {d with isMutable := false}}
  | _,_ => pure ()

private def inspect (path name : String) (count sites : Nat) (expected : List (Nat × String))
    (calls : List Edge) : IO Unit := do
  let p ← Samples.program path
  unless p.package == name do failCase s!"expected {name}"
  let ids := p.fns.zipIdx.filterMap fun (f,i) => if f.body.isSome then some i else none
  unless ids == List.range' 5 count do failCase s!"body indices {name}"
  let some slots := stable p (ids.length+1) ids | failCase s!"search budget {name}"
  unless StaticFlow.selection p slots do failCase s!"selection {name}"
  if StaticFlow.selection p [] || StaticFlow.selection p (p.fns.length::slots) then
    failCase s!"empty or out-of-range {name}"
  let mut found := []
  let mut edges := []
  let mut seen := 0
  let mut covered := 0
  for i in ids do
    let some f := p.fns[i]? | failCase "body slot"
    let some code := f.body | failCase "missing body"
    let xs := gather code
    let n := (xs.filter fun x => Machine.marked p x.kind).length
    seen := seen + n
    let label := s!"{name} {i} {fullName f} [{n}]"
    unless slots.contains i do
      if StaticFlow.selection p (i::slots) then failCase s!"unexpected extension {label}"
      let why := if !Calls.declared p f then "declaration" else
        if StaticFlow.accepts p f ids.contains then "removed dependency" else "body"
      IO.println s!"refuse {label} {why}"
      continue
    found := found ++ [(i,fullName f)]
    covered := covered + n
    altered p slots f i code
    let mut localCalls := []
    for x in xs do
      let .Call dst (.Fn j) args gs := x.kind | continue
      let some g := p.fns[j]? | failCase s!"missing callee {label}"
      let op := match g.intrinsic with | some (.Host o) => some o | _ => none
      edges := edges ++ [(i,x.site,j,fullName g,op)]
      if op.isNone && (Calls.printSite p dst j args gs).isNone && !localCalls.contains j then
        localCalls := j :: localCalls
        direct p slots f g j
    unless StaticFlow.function p f == localCalls.isEmpty do failCase s!"baseline drift {label}"
    IO.println s!"pass {label}"
  unless found == expected && edges == calls && seen == sites do failCase s!"coverage {name}"
  IO.println s!"{name} {slots.length}/{count} functions {covered}/{seen} host sites"

def main (paths : List String) : IO Unit := do
  let [gate,files,echo,tls,crypto] := paths | failCase "expected Gate, Files, Echo, TLS and Crypto"
  inspect gate "gate" 4 1 [(5,"main::draw"),(6,"main::main"),(7,"main::nothing_to_test_without_the_host"),
    (8,"selection::accepts")] [(5,2,9,"@builtin::os_random",some .Random),
      (5,8,8,"selection::accepts",none),(6,0,5,"main::draw",none),
      (6,2,3,"@builtin::print_str",none),(6,3,4,"@builtin::println",none)]
  inspect files "files" 3 10 [(5,"main::expected"),(6,"main::files"),(7,"main::main")]
    [(6,0,14,"@builtin::os_tempfile",some .Temporary),(6,8,16,"@builtin::os_write",some .Write),
     (6,11,11,"@builtin::os_read_at",some .ReadAt),(6,15,9,"@builtin::os_close",some .Close),
     (6,30,5,"main::expected",none),(7,1,8,"@builtin::os_arg",some .Arg),
     (7,7,17,"@builtin::print_bytes",none),(7,8,10,"@builtin::os_env_get",some .EnvGet),
     (7,14,17,"@builtin::print_bytes",none),(7,15,4,"@builtin::println",none),
     (7,16,15,"@builtin::os_unix_ms",some .UnixMs),(7,17,0,"@builtin::print_int",none),
     (7,18,4,"@builtin::println",none),(7,19,13,"@builtin::os_steady_ms",some .SteadyMs),
     (7,21,12,"@builtin::os_sleep_ms",some .Sleep),
     (7,23,13,"@builtin::os_steady_ms",some .SteadyMs),(7,37,6,"main::files",none)]
  let ports := fun (i : Nat) (sites : List Nat) =>
    sites.map fun n => (i,n,17,"echo::parse_port",(none : Option Schema.HostOp))
  inspect echo "echo" 16 9 [(5,"main::send_all"),(6,"main::shift"),(8,"main::listen_port"),
    (9,"main::connection_limit"),(11,"main::parses_ports"),
    (12,"main::shifting_keeps_the_next_line_and_partial_tail"),
    (13,"main::serve_connection::{closure#0}"),(15,"echo::empty_stats"),
    (16,"echo::record"),(17,"echo::parse_port"),(18,"echo::records_keep_sent_below_received"),
    (19,"echo::port_boundaries"),(20,"lines::frame")]
    ([(5,4,30,"@builtin::os_send",some .Send),(8,1,26,"@builtin::os_env_get",some .EnvGet)] ++
     ports 8 [12] ++ [(9,1,26,"@builtin::os_env_get",some .EnvGet)] ++ ports 9 [12] ++
     ports 11 [0,2] ++ [(12,1,6,"main::shift",none),(12,3,6,"main::shift",none),
       (13,0,16,"echo::record",none),(18,0,15,"echo::empty_stats",none)] ++
     ([2,4,6,8].map fun n => (18,n,16,"echo::record",none)) ++
     ports 19 [0,2,4,7,9,11,13,16,18,20,23,25,27,29,32,34,36,38,40])
  inspect tls "tls" 5 34 [(5,"main::credential_size"),(6,"main::credential"),(7,"main::upgrade"),(8,"main::serve"),
     (9,"main::main")]
    [(6,0,13,"@builtin::os_env_get",some .EnvGet),(6,3,5,"main::credential_size",none),
     (7,3,22,"@builtin::os_tls_connect",some .TlsConnect),
     (7,8,26,"@builtin::os_tls_verified",some .TlsVerified),(7,13,6,"main::credential",none),
     (7,15,6,"main::credential",none),(7,17,6,"main::credential",none),
     (7,29,16,"@builtin::os_net_close",some .NetClose),
     (7,37,21,"@builtin::os_tls_client",some .TlsClient),
     (7,51,21,"@builtin::os_tls_client",some .TlsClient),
     (8,0,14,"@builtin::os_listen",some .Listen),
     (8,5,15,"@builtin::os_local_port",some .LocalPort),(8,7,0,"@builtin::print_int",none),
     (8,8,4,"@builtin::println",none),(8,9,10,"@builtin::os_accept",some .Accept),
     (8,11,16,"@builtin::os_net_close",some .NetClose),(8,23,6,"main::credential",none),
     (8,25,6,"main::credential",none),(8,27,6,"main::credential",none),
     (8,44,16,"@builtin::os_net_close",some .NetClose),
     (8,53,25,"@builtin::os_tls_server_no_client_auth",some .TlsServerNoClientAuth),
     (8,61,24,"@builtin::os_tls_server",some .TlsServer),(8,66,0,"@builtin::print_int",none),
     (8,67,4,"@builtin::println",none),(8,70,18,"@builtin::os_send",some .Send),
     (8,72,16,"@builtin::os_net_close",some .NetClose),
     (8,83,20,"@builtin::os_tls_alpn",some .TlsAlpn),(8,94,27,"@builtin::print_bytes",none),
     (8,98,23,"@builtin::os_tls_peer_der",some .TlsPeerDer),
     (8,109,27,"@builtin::print_bytes",none),(8,111,17,"@builtin::os_recv",some .Recv),
     (8,116,18,"@builtin::os_send",some .Send),(8,118,16,"@builtin::os_net_close",some .NetClose),
     (9,3,11,"@builtin::os_arg",some .Arg),(9,5,11,"@builtin::os_arg",some .Arg),
     (9,7,11,"@builtin::os_arg",some .Arg),(9,54,8,"main::serve",none),
     (9,88,12,"@builtin::os_connect",some .Connect),(9,97,7,"main::upgrade",none),
     (9,99,0,"@builtin::print_int",none),(9,100,4,"@builtin::println",none),
     (9,103,18,"@builtin::os_send",some .Send),(9,105,16,"@builtin::os_net_close",some .NetClose),
     (9,115,26,"@builtin::os_tls_verified",some .TlsVerified),
     (9,121,23,"@builtin::os_tls_peer_der",some .TlsPeerDer),
     (9,133,23,"@builtin::os_tls_peer_der",some .TlsPeerDer),
     (9,144,27,"@builtin::print_bytes",none),(9,146,20,"@builtin::os_tls_alpn",some .TlsAlpn),
     (9,157,27,"@builtin::print_bytes",none),(9,158,18,"@builtin::os_send",some .Send),
     (9,164,17,"@builtin::os_recv",some .Recv),(9,169,27,"@builtin::print_bytes",none),
     (9,170,19,"@builtin::os_shutdown",some .Shutdown),
     (9,172,16,"@builtin::os_net_close",some .NetClose)]
  inspect crypto "crypto" 4 3 [(5,"main::vectors"),(6,"main::sign"),(7,"main::sign_prefix"),(8,"main::main")]
    [(5,1,11,"@builtin::os_x25519_public",some .X25519Public),
     (5,7,12,"@builtin::print_bytes",none),(5,10,9,"@builtin::os_argon2id",some .Argon2id),
     (5,16,12,"@builtin::print_bytes",none),(5,17,6,"main::sign",none),
     (6,5,7,"main::sign_prefix",none),(6,10,7,"main::sign_prefix",none),
     (6,18,12,"@builtin::print_bytes",none),(7,0,10,"@builtin::os_bls_sign",some .BlsSign),
     (8,0,5,"main::vectors",none)]
