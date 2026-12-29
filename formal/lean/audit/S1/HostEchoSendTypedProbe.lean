import HostEchoSendTyped
import HostReadyInputs

open Makoto.S1 Schema Raw Full HostLive HostLive.StaticFlow
open HostLive.Samples (failCase)
set_option autoImplicit false
set_option maxRecDepth 8192

private def observe : Machine.Obs := fun _ _ => []

private def script (statuses : List Int) : Machine.Tape observe := fun n a =>
  let r : Host.Reply := ⟨statuses[n]?.getD (-75),[]⟩
  if h : Host.Admitted observe a.call a.initial r then ⟨r,h⟩
  else Host.fallback observe a.call a.initial

private def data : List Int := (List.range 4096).map (fun i => (i % 256 : Nat))

private def invoke (p : Schema.Program) (f : Func) (high : Nat) (conn : Int)
    (k : Nat) (replies : List Int) (sent : Nat) : IO Unit := do
  let values := EchoSend.args conn data k
  let some t := Calls.prepare p f values | failCase "sender arguments"
  let some c := Raw.beginAt machine p 5 | failCase "sender entry"
  let b : Raw.Budget := ⟨high,1⟩
  let start : Machine.Memory observe :=
    ⟨Calls.boot f 5 t b,Effects.World.finite [],script replies⟩
  let .success out := drive machine (Machine.engine observe) p f b (10*high+4) c start
    | failCase "sender execution"
  let progress : Full.Value := .node (.record 0)
    [number replies.length .Usize,number sent .Usize,number (replies.getLast?.getD 0) .I64]
  let locals := out.memory.calls.live.store.locals
  unless sent ≤ k && out.value == number sent .Usize && locals.take 3 == values.take 3 &&
      locals[3]? == some progress && Calls.finish p out.memory.calls out.value &&
      out.memory.world.history == List.replicate replies.length Effect.net do
    failCase "sender result, shared input or final progress"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected echo.json"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless EchoSend.verify bs do failCase "sender certificate"
  let some p := WindowRows.decode bs | failCase "canonical Core"
  let some f := p.fns[5]? | failCase "sender"
  let some code := f.body | failCase "sender body"
  let some (TypeDef.Struct d) := p.types[0]? | failCase "progress"
  let first :: rest := f.ensures | failCase "postconditions"
  let .Binary .And bound ack := first.prop.kind | failCase "bound and acknowledgment"
  let changed := {first with prop := {first.prop with kind := .Binary .And ack bound}}
  let edits := [{f with params := f.params.set 1 ⟨1,.RefMut⟩},
    {f with params := f.params.set 3 ⟨3,.Ref⟩}, {f with ret := .Int .I64},
    {f with requires := f.requires.take 1}, {f with requires := f.requires.drop 1},
    {f with ensures := rest}, {f with ensures := changed::rest}]
  for bad in edits do
    if EchoSend.check p bad then failCase "sender contract change"
  let report := {d with fields := d.fields.reverse}
  if EchoSend.check {p with types := p.types.set 0 (.Struct report)} f then
    failCase "progress field order"
  let cases : List (Int × Nat × List Int × Nat) :=
    [(-9223372036854775808,0,[],0), (41,1,[1],1), (43,4096,[4096],4096),
     (9223372036854775807,4096,[4095,1],4096), (17,4095,[1024,0],1024),
     (21,4096,[2048,-4095],2048), (0,2,[-1],0)]
  for (conn,k,replies,sent) in cases do
    invoke p f (Repeat.duration code + 1) conn k replies sent
  for bad in [-9223372036854775809,9223372036854775808] do
    if (Calls.prepare p f (EchoSend.args bad data 1)).isSome then failCase "out of range connection"
  if (Calls.prepare p f (EchoSend.args 0 (256 :: data.tail) 1)).isSome then failCase "invalid byte"
  IO.println s!"Echo send_all, {cases.length} executions with 4096-byte slices, prefix lengths 0, 1, 2, 4095, 4096."
  IO.println s!"Rejected {edits.length+1} declaration edits and 3 invalid inputs."
