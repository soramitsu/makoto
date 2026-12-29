import HostFlowSelection
import HostReadyInputs

/-! Exercise exclusive returns in two released callers. The TLS run
    uses synthetic data. A host reply must satisfy the effect contract
    and the recorded arguments and returned bytes must match the trial. -/
open Makoto.S1 Schema Raw Full HostLive
open HostLive.Samples (program failCase)
set_option autoImplicit false
set_option maxHeartbeats 3000000

private def watch : Machine.Obs := fun _ _ => []
private abbrev Mem := Machine.Memory watch

private def script (xs : List Host.Reply) : Machine.Tape watch := fun n a =>
  let r := xs[n]?.getD ⟨-4095,[]⟩
  if h : Host.Admitted watch a.call a.initial r then ⟨r,h⟩
  else Host.fallback watch a.call a.initial

private def history (p : Schema.Program) (slots : List Nat) (i depth : Nat)
    (args : List Full.Value) (xs : List Host.Reply) (expected : Full.Value) : IO (List Mem) := do
  unless slots.contains i && StaticFlow.selection p slots do failCase "unchecked call graph"
  let some f := p.fns[i]? | failCase "no caller"
  let some s := Calls.prepare p f args | failCase "arguments"
  let some c := Raw.beginAt Raw.machine p i | failCase "control"
  let budget : Raw.Budget := ⟨320,depth⟩
  let initial : Mem := ⟨Calls.boot f i s budget,Effects.World.finite [],script xs⟩
  let out := Full.drive Raw.machine (Machine.engine watch) p f budget 512 c initial
  let .success done := out | do
    let .rejected err site tick := out | failCase "unexpected outcome"
    failCase s!"{p.package} failed at site {site} tick {tick}, fault {err.ctorIdx}"
  unless done.value == expected && done.memory.calls.live.fid == i &&
      done.memory.calls.saved.isEmpty && done.memory.calls.room + 1 == depth &&
      done.memory.world.history.length == xs.length && Calls.finish p done.memory.calls expected do
    failCase s!"{p.package} result or depth"
  return initial::done.history

/-- The saved store has one hole per borrowed element. Returning one
    fewer or one more element must fail at the original destination. -/
private def restored (s t : Calls.State) (k dst : Nat) (data : Host.Bytes)
    (value : Full.Value) : IO Unit := do
  let [up] := s.saved | failCase "saved caller"
  let [(j,some ⟨slot,[]⟩)] := s.live.back | failCase "exclusive target"
  let holes : Full.Value := .node .array (List.replicate data.length empty)
  let buf := HostLive.encode data
  unless j == k && slot == dst && s.live.store.locals[k]? == some buf &&
      up.store.locals[dst]? == some holes && t.live.store.locals[dst]? == some buf &&
      t.live.fid == up.fid && t.saved.isEmpty && t.room == s.room+1 do
    failCase "wrong caller buffer or loan metadata"
  let mut expected := up.store.locals.set dst buf
  if let some d := s.live.dst then expected := expected.set d value
  unless t.live.store.locals == expected do failCase "unrelated slot changed"
  for bad in [data.drop 1,0::data] do
    if (Calls.resume up s.live.dst [(some ⟨slot,[]⟩,HostLive.encode bad)] value).isSome then
      failCase "accepted changed loan length"

private def echo (p : Schema.Program) : IO Unit := do
  let states ← history p [12,6] 12 2 [] [] Full.unit
  let buffers : List Host.Bytes :=
    [[97,10,98,99,10,100],[98,99,10,100,10,100],[100,99,10,100,10,100]]
  let mut entered := 0
  let mut returned := 0
  for s in states, t in states.drop 1 do
    let a := s.calls
    let b := t.calls
    if a.live.fid == 12 && b.live.fid == 6 then
      let some bytes := buffers[entered]? | failCase "extra shift"
      unless entered == returned && b.live.store.locals[0]? == some (HostLive.encode bytes) &&
          b.live.dst.isNone && b.room == 0 do failCase "shift entry"
      entered := entered+1
    if a.live.fid == 6 && b.live.fid == 12 then
      returned := returned+1
      let some bytes := buffers[returned]? | failCase "extra return"
      restored a b 0 0 bytes Full.unit
  unless entered == 2 && returned == 2 do failCase "expected two shifts"
  IO.println "echo shift returned two six-byte loans, rejected four changed lengths"

private def textBytes (s : String) : Host.Bytes := s.toUTF8.data.toList.map UInt8.toFin

private def callAt (p : Schema.Program) (s : Calls.State) (site : Nat) : IO HostLive.Site := do
  let some f := p.fns[s.live.fid]? | failCase "host caller"
  let some code := f.body | failCase "host body"
  let some x := (Samples.gather code).find? (·.site == site) | failCase "host instruction"
  let some (_,a) := Machine.check p s x.kind | failCase "host preparation"
  return a

private def tls (p : Schema.Program) : IO Unit := do
  let keys := ["MAKOTO_TLS_CA","MAKOTO_TLS_CERT","MAKOTO_TLS_KEY"].map textBytes
  let host : Host.Bytes := [97,98]
  let env : List Host.Reply := [⟨2,List.replicate 4096 31⟩,⟨-2,List.replicate 4096 49⟩,
    ⟨3,List.replicate 4096 72⟩]
  let sizes : List Int := [2,0,3]
  let states ← history p [5,6,7] 7 3 [number 17 .I64,number 84 .U8,HostLive.encode host]
    (env ++ [⟨0,[]⟩]) (number 0 .I64)
  let mut returned := 0
  let mut envCalls := 0
  let mut sizesReturned := 0
  let mut last := 0
  for s in states, t in states.drop 1 do
    let a := s.calls
    let b := t.calls
    if a.live.fid == 7 && b.live.fid == 6 then
      let some key := keys[returned]? | failCase "extra credential call"
      unless b.live.views == [0] && b.live.dst == some (12+2*returned) && b.room == 1 &&
          b.live.store.locals[0]? == some (HostLive.encode key) &&
          b.live.store.locals[1]? == some (HostLive.encode (List.replicate 4096 0)) do
        failCase "wrong constant or mutable argument"
    if t.world.history.length != s.world.history.length then
      let req ← callAt p a (if a.live.fid == 6 then 0 else 51)
      if req.op == .EnvGet then
        let some key := keys[envCalls]? | failCase "extra environment key"
        let some reply := env[envCalls]? | failCase "extra environment reply"
        unless req.actuals == [.shared key,.buffer 1 (List.replicate 4096 0)] &&
            decide (Host.Admitted watch req.call req.initial reply) &&
            b.live.store.locals[1]? == some (HostLive.encode reply.written) &&
            b.live.store.locals[2]? == some (number reply.status .I64) do
          failCase "environment contents or status"
        envCalls := envCalls+1
      else
        unless req.op == .TlsClient && req.actuals == [.scalar .I64 17,.shared host,.scalar .Usize 2,
            .shared [31,31],.shared [],.shared [72,72,72],.shared [2,104,50,8,104,116,116,112,47,49,46,49],
            .scalar .U64 0] do failCase "TLS received incorrect prefixes"
        last := last+1
    if a.live.fid == 5 && b.live.fid == 6 then
      let some n := sizes[sizesReturned]? | failCase "extra credential_size result"
      unless a.saved.length == 2 && a.room == 0 && b.saved.length == 1 && b.room == 1 &&
          b.live.store.locals[5]? == some (number n .I64) do failCase "credential_size result"
      sizesReturned := sizesReturned+1
    if a.live.fid == 6 && b.live.fid == 7 then
      let some n := sizes[returned]? | failCase "unexpected return"
      let some reply := env[returned]? | failCase "missing reply"
      restored a b 1 (9+returned) reply.written (number n .I64)
      returned := returned+1
  unless envCalls == 3 && sizesReturned == 3 && returned == 3 && last == 1 do failCase "TLS trace"
  IO.println "tls upgrade restored three 4096-byte loans, rejected six changed lengths"

def main (paths : List String) : IO Unit := do
  let [ep,tp] := paths | failCase "expected echo.json and tls.json"
  let e ← program ep
  let t ← program tp
  unless e.package == "echo" && t.package == "tls" do failCase "package identity"
  echo e
  tls t
