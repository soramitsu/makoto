import HostMutableJoin
import HostReadyInputs

/-! Replay the two mutable calls in Crypto sign using synthetic replies.
    Inspect both saved caller stores, the restored arrays and the projected
    output event. The fixed observation here is arbitrary test data. -/
open Makoto.S1 Schema Raw Full HostLive HostLive.Samples StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def bytes (s : String) : Host.Bytes := s.toUTF8.data.toList.map UInt8.toFin
private def key : Host.Bytes := 1 :: List.replicate 31 0
private def message := bytes "abc-unused"
private def domain := bytes "BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_AUG_"
private def expected : HostLive.Inputs :=
  [.bytes key,.bytes (message.take 3),.scalar 3,.bytes domain,.bytes (bytes "aug")]
private def pattern : Host.Bytes := [0,255,10] ++ List.replicate 93 42
private def obs : Machine.Obs := fun op xs =>
  if op = .blsSign ∧ xs = expected then pattern else []

private def tape (xs : List Host.Reply) : Machine.Tape obs := fun i a =>
  let r := xs[i]?.getD ⟨-83,[]⟩
  if ok : Host.Admitted obs a.call a.initial r then ⟨r,ok⟩
  else Host.fallback obs a.call a.initial

private def inspectReply (p : Schema.Program) (second : Bool) (r : Host.Reply)
    (k : StmtKind) (s t : Machine.Memory obs) : IO Unit := do
  let some (_,a) := Machine.check p s.calls k | failCase "missing request"
  let raw := (s.tape 0 a).val
  let n := if second then 97 else 95
  let old := List.replicate n 7
  let target := if second then 6 else 3
  let dst := if second then 7 else 4
  let shared := [HostLive.encode key,HostLive.encode message,HostLive.encode domain]
  let [up] := s.calls.saved | failCase "missing suspended caller"
  unless up.fid == 6 && up.store.locals[target]? == some (.node .array (List.replicate n empty)) &&
      s.calls.live.fid == 7 && s.calls.live.views == [0,1,2] &&
      s.calls.live.back == [(3,some ⟨target,[]⟩)] && s.calls.live.dst == some dst &&
      s.calls.live.store.locals == shared ++ [HostLive.encode old,empty] do failCase "loan or argument"
  unless a.op == .BlsSign && a.callee == 10 && a.slot == some 3 && a.dst == 4 &&
      a.old == old && a.call.inputs == expected && decide (Host.Admitted obs a.call a.initial r) &&
      raw.status == r.status && raw.written == r.written do failCase "host input or reply"
  let after := if second then r.written ++ [7] else old
  unless t.calls.live.store.locals == shared ++ [HostLive.encode after,number r.status .I64] do
    failCase "incorrect write window"
  let invalid : List Host.Reply := if second then
    [⟨96,List.replicate 96 3⟩,⟨r.status,r.written.drop 1⟩]
    else [⟨96,pattern⟩,⟨-4096,[]⟩]
  for bad in invalid do
    if (HostLive.finish obs s.calls.live.store s.world a bad).isSome then failCase "invalid reply"
  for wrong in [after.drop 1,0::after] do
    if (Calls.resume up (some dst) [(some ⟨target,[]⟩,HostLive.encode wrong)] (number r.status .I64)).isSome then
      failCase "changed loan length"

private def inspect (p : Schema.Program) (xs : List Host.Reply) (printed : Bool)
    (b : Budget) (c : Config Window) (initial : Machine.Memory obs)
    (out : Full.Answer Window (Machine.Memory obs) Full.Value) : IO Unit := do
  let mut z := c
  let mut s := initial
  let mut hosts := 0
  let mut events := 0
  let mut restored := 0
  for advice in out.choices, t in out.history do
    unless z.live.fid == s.calls.live.fid && z.saved.length == s.calls.saved.length &&
        Calls.shape p t.calls && (Calls.engine.books t.calls).isEmpty &&
        t.world.history.isEmpty && t.world.stdout.isEmpty && t.world.stderr.isEmpty do
      failCase "control or ownership"
    if let .block w :: _ := z.live.stack then
      if let some (stmt,_) := machine.fetch w then
        if Machine.marked p stmt.kind then
          let some r := xs[hosts]? | failCase "extra host request"
          inspectReply p (hosts == 1) r stmt.kind s t
          hosts := hosts+1
        if let .Call none (.Fn i) args ghosts := stmt.kind then
          let some output := Calls.printSite p none i args ghosts | failCase "console site"
          let some (.inl bs) := output.event s.calls.live.store | failCase "console event"
          unless z.live.fid == 6 && stmt.site == 18 && bs == pattern.map Fin.val do
            failCase "wrong output range"
          events := events+1
    if s.calls.live.fid == 7 && t.calls.live.fid == 6 then
      let [up] := s.calls.saved | failCase "lost caller"
      let [(3,some ⟨target,[]⟩)] := s.calls.live.back | failCase "missing writeback"
      let some dst := s.calls.live.dst | failCase "missing status destination"
      let some buf := s.calls.live.store.locals[3]? | failCase "missing child buffer"
      let some status := s.calls.live.store.locals[4]? | failCase "missing child status"
      unless t.calls.live.store.locals == (up.store.locals.set target buf).set dst status &&
          t.calls.saved.isEmpty && t.calls.room == 1 do failCase "exclusive return"
      restored := restored+1
    z := (Raw.step machine p b advice z).state
    s := t
  unless hosts == 2 && restored == 2 && events == (if printed then 1 else 0) &&
      z.ticks == out.state.ticks do failCase "trace length"

private def runCase (p : Schema.Program) (f : Func) (short full : Host.Reply) : IO Unit := do
  let some s := Calls.prepare p f [] | failCase "arguments"
  let some c := Raw.beginAt machine p 6 | failCase "control"
  let xs := [short,full]
  let initial := fun b => Machine.Memory.mk (Calls.boot f 6 s b) (Effects.World.finite []) (tape xs)
  let run := fun (steps fuel depth : Nat) =>
    let b : Budget := ⟨steps,depth⟩
    drive machine (Machine.engine obs) p f b fuel c (initial b)
  let printed := full.status == 96
  let (steps,fuel,site) := if printed then (23,24,19) else (21,21,16)
  let .success out := run steps fuel 2 | failCase "exact budget"
  let m := out.memory.calls
  unless out.value == number (if printed then 0 else 3) .U8 && m.live.fid == 6 &&
      m.live.store.locals[3]? == some (HostLive.encode (List.replicate 95 7)) &&
      m.live.store.locals[6]? == some (HostLive.encode (full.written ++ [7])) &&
      out.choices.length == fuel && out.history.length == fuel && out.state.ticks == steps &&
      Calls.finish p m out.value do failCase "signed result or sentinel"
  inspect p xs printed ⟨steps,2⟩ c (initial ⟨steps,2⟩) out
  let .rejected .limit 5 6 := run steps fuel 1 | failCase "depth"
  let .rejected .limit i t := run (steps-1) fuel 2 | failCase "steps"
  let .rejected .limit j u := run steps (fuel-1) 2 | failCase "fuel"
  unless i == site && j == site && t == steps && u+1 == steps do failCase "limit point"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected crypto.json"
  let p ← program path
  let some f := p.fns[6]? | failCase "missing sign"
  let some code := f.body | failCase "missing code"
  unless p.package == "crypto" && f.name.name == "sign" && selection p [6,7] &&
      Sequence.chain p (Sequence.byMutable 7) code do failCase "signature or edge"
  let short : List Host.Reply := [⟨-1,[]⟩,⟨-4095,List.replicate 96 63⟩]
  let full : List Host.Reply := [⟨-1,List.replicate 96 9⟩,⟨-4095,List.replicate 96 255⟩,⟨96,pattern⟩]
  for a in short do
    for b in full do runCase p f a b
  IO.println ("Crypto sign, 6 exact returns, 12 restored loans, 2 console events, " ++
    "12 short budgets, 6 depth limits, 24 invalid replies and 24 changed lengths rejected")
