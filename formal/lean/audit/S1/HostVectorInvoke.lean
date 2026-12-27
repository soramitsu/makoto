import HostSignRows
import HostReadyInputs

/-! Exercise the released vectors and main bodies using synthetic observations
    and admitted replies. Output is inspected at the source print sites as the
    machine projects console events away. This performs no primitive operation. -/
open Makoto.S1 Schema Raw Full HostLive HostLive.Samples StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def first : Host.Bytes := [0,255] ++ List.replicate 30 13
private def second : Host.Bytes := [255,0] ++ List.replicate 30 23
private def third : Host.Bytes := [0,255,10] ++ List.replicate 93 42
private def obs : Machine.Obs := fun op _ => match op with
  | .x25519Public => first
  | .argon2id => second
  | .blsSign => third
  | _ => []

private def replies (code : Nat) : List Host.Reply :=
  if code == 1 then [⟨-4095,List.replicate 32 15⟩]
  else ⟨32,first⟩ :: (if code == 2 then [⟨-1,List.replicate 32 24⟩]
    else [⟨32,second⟩,⟨-1,[]⟩,if code == 3 then ⟨-4095,List.replicate 96 4⟩ else ⟨96,third⟩])

private def prints (code : Nat) : List (Nat × Nat × Host.Bytes) :=
  if code == 1 then [] else (5,7,first) :: (if code == 2 then []
    else (5,16,second) :: (if code == 3 then [] else [(6,18,third)]))

private def tape (xs : List Host.Reply) : Machine.Tape obs := fun i a =>
  let r := xs[i]?.getD ⟨-83,[]⟩
  if ok : Host.Admitted obs a.call a.initial r then ⟨r,ok⟩
  else Host.fallback obs a.call a.initial

private def request (p : Schema.Program) (n fid site : Nat) (a : HostLive.Site) : Bool :=
  match n,a.call.inputs with
  | 0,[.bytes xs] =>
    fid == 5 && site == 1 && a.op == .X25519Public && a.callee == 11 && a.dst == 1 &&
    a.slot == some 0 && a.old == List.replicate 32 0 && Constant.bytes p 0 == some (xs.map Fin.val)
  | 1,xs =>
    fid == 5 && site == 10 && a.op == .Argon2id && a.callee == 9 && a.dst == 6 &&
    a.slot == some 0 && a.old == first && xs == [.bytes (List.replicate 32 1),.scalar 32,
      .bytes (List.replicate 16 2),.scalar 32,.scalar 3,.scalar 4]
  | i,[.bytes xs,.bytes msg,.scalar 3,.bytes domain,.bytes aug] =>
    (i == 2 || i == 3) && fid == 7 && site == 0 && a.op == .BlsSign && a.callee == 10 &&
    a.dst == 4 && a.slot == some 3 && a.old == List.replicate (if i == 2 then 95 else 97) 7 &&
    xs.length == 32 && msg == [97,98,99] && domain.length == 43 && aug == [97,117,103]
  | _,_ => false

private def inspectReply (p : Schema.Program) (n : Nat) (r : Host.Reply)
    (stmt : Stmt) (s t : Machine.Memory obs) : IO Unit := do
  let some (_,a) := Machine.check p s.calls stmt.kind | failCase "request"
  unless request p n s.calls.live.fid stmt.site a do failCase s!"wrong host input {n}"
  let actual := (s.tape 0 a).val
  unless decide (Host.Admitted obs a.call a.initial r) && actual.status == r.status &&
      actual.written == r.written do failCase "unexpected fallback"
  let some j := a.slot | failCase "missing buffer"
  let after := if n == 2 then a.old else if n == 3 then r.written ++ [7] else r.written
  unless t.calls.live.store.locals == ((s.calls.live.store.locals.set j (HostLive.encode after)).set
      a.dst (number r.status .I64)) do failCase "status, writeback or sentinel"
  let len : Nat := if n < 2 then 32 else 96
  let bad : List Host.Reply := [⟨-4096,r.written⟩,⟨len,List.replicate len 3⟩]
  for wrong in bad do
    if (HostLive.finish obs s.calls.live.store s.world a wrong).isSome then failCase "bad reply"

private def inspect (p : Schema.Program) (code : Nat) (b : Budget) (c : Config Window)
    (initial : Machine.Memory obs) (out : Full.Answer Window (Machine.Memory obs) Full.Value) :
    IO Unit := do
  let mut z := c
  let mut s := initial
  let mut hosts := 0
  let mut events := 0
  for advice in out.choices, t in out.history do
    unless z.live.fid == s.calls.live.fid && z.saved.map (·.fid) == s.calls.saved.map (·.fid) &&
        Calls.shape p t.calls && (Calls.engine.books t.calls).isEmpty &&
        t.world.history.isEmpty && t.world.stdout.isEmpty && t.world.stderr.isEmpty do
      failCase "control, ownership or projection"
    if let .block w :: _ := z.live.stack then
      if let some (stmt,_) := machine.fetch w then
        if Machine.marked p stmt.kind then
          let some r := (replies code)[hosts]? | failCase "extra host request"
          inspectReply p hosts r stmt s t
          hosts := hosts+1
        if let .Call none (.Fn i) args ghosts := stmt.kind then
          let some output := Calls.printSite p none i args ghosts | failCase "console site"
          let some (.inl bs) := output.event s.calls.live.store | failCase "console event"
          let some (fid,site,bytes) := (prints code)[events]? | failCase "extra output"
          unless z.live.fid == fid && stmt.site == site && bs == bytes.map Fin.val do
            failCase "wrong projected bytes"
          events := events+1
    if s.calls.live.fid == 5 && t.calls.live.fid == 8 then
      unless t.calls.live.store.locals[0]? == some (number code .U8) do failCase "vectors return"
    if s.calls.live.fid == 6 && t.calls.live.fid == 5 then
      unless t.calls.live.store.locals[9]? == some (number code .U8) do failCase "sign return"
    z := (Raw.step machine p b advice z).state
    s := t
  unless hosts == (replies code).length && events == (prints code).length &&
      z.ticks == out.state.ticks do failCase "trace length"

private def runCase (p : Schema.Program) (f : Func) (fid code : Nat) : IO Unit := do
  let some s := Calls.prepare p f [] | failCase "arguments"
  let some c := Raw.beginAt machine p fid | failCase "control"
  let initial := fun b => Machine.Memory.mk (Calls.boot f fid s b) (Effects.World.finite [])
    (tape (replies code))
  let run := fun (steps fuel depth : Nat) =>
    let b : Budget := ⟨steps,depth⟩
    drive machine (Machine.engine obs) p f b fuel c (initial b)
  let outer := if fid == 8 then 1 else 0
  let (ticks,history,frames,last) := match code with
    | 1 => (7,7,1,6)
    | 2 => (15,16,1,15)
    | 3 => (38,40,3,18)
    | _ => (40,43,3,18)
  let (steps,fuel,depth) := (ticks+2*outer,history+2*outer,frames+outer)
  let site := if fid == 8 then 1 else last
  let .success out := run steps fuel depth | failCase s!"exact budget {fid} {code}"
  let m := out.memory.calls
  unless out.value == number code .U8 && m.live.fid == fid && m.saved.isEmpty &&
      out.choices.length == fuel && out.history.length == fuel && out.state.ticks == steps &&
      Calls.finish p m out.value do failCase s!"result or budget {fid} {code}"
  inspect p code ⟨steps,depth⟩ c (initial ⟨steps,depth⟩) out
  let .rejected .limit i t := run (steps-1) fuel depth | failCase "steps"
  let .rejected .limit j u := run steps (fuel-1) depth | failCase "fuel"
  unless i == site && j == site && t == steps && u+1 == steps do failCase "limit point"
  if fid == 8 then
    let .rejected .limit 0 1 := run steps fuel 1 | failCase "vectors depth"
  if frames == 3 then
    let .rejected .limit 17 n := run steps fuel (outer+1) | failCase "sign depth"
    let .rejected .limit 5 k := run steps fuel (outer+2) | failCase "wrapper depth"
    unless n == 16+outer && k == 22+outer do failCase "depth ticks"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected crypto.json"
  let p ← program path
  unless p.package == "crypto" && p.entry == some 8 && selection p [8,5,6,7] && SignRows.verify p do
    failCase "package or selected graph"
  for (i,name) in [(5,"vectors"),(8,"main")] do
    let some f := p.fns[i]? | failCase "missing entry"
    unless f.name.name == name && f.params.isEmpty && decide (f.ret = .Int .U8) do
      failCase "signature"
    for code in [1,2,3,0] do runCase p f i code
  IO.println ("Crypto vectors and main, 8 exact returns, 22 host replies, 12 projected byte events, " ++
    "16 short budgets, 12 depth limits and 44 invalid replies rejected")
