import HostCredentialRun
import HostFlowSelection
import HostReadyInputs

/-! Exercise credential and its two-value size helper in the decoded TLS
    program. A synthetic EnvGet can report a length greater than capacity.
    On errors too, it supplies the whole mutable buffer. -/
open Makoto.S1 Schema Raw Full HostLive HostLive.Samples
set_option autoImplicit false
set_option maxRecDepth 8192

private def obs : Machine.Obs := fun _ _ => []

private def tape (r : Host.Reply) : Machine.Tape obs := fun i a =>
  if i = 0 then
    if ok : Host.Admitted obs a.call a.initial r then ⟨r,ok⟩
    else Host.fallback obs a.call a.initial
  else Host.fallback obs a.call a.initial

private def key : Host.Bytes := "MAKOTO_TLS_CA".toUTF8.data.toList.map UInt8.toFin

/-- Capacity, host status and expected result. -/
private def trials : List (Nat × Int × Int) := [
  (0,-2,0),(0,0,-22),(0,1,-22),
  (1,-2,0),(1,1,1),(1,2,-22),
  (8,-4095,-22),(8,-3,-22),(8,-2,0),(8,-1,-22),(8,0,-22),
  (8,1,1),(8,7,7),(8,8,8),(8,9,-22),(8,9223372036854775807,-22),
  (4096,4096,4096),(4096,4097,-22)]

private def runCase (p : Schema.Program) (f : Func) (k : StmtKind)
    (n : Nat) (status result : Int) : IO Unit := do
  let old : Host.Bytes := List.replicate n 0
  let bytes : Host.Bytes := List.replicate n 173
  let reply := Host.Reply.mk status bytes
  let some s := Calls.prepare p f [encode key,encode old] | failCase "credential arguments"
  let some c := Raw.beginAt machine p 6 | failCase "control"
  let some a := HostLive.prepare p f s k | failCase "EnvGet"
  let supplied := (tape reply 0 a).val
  unless a.op == .EnvGet && a.callee == 13 && a.slot == some 1 && a.dst == 2 &&
      a.actuals == [.shared key,.buffer 1 old] && decide (Host.Admitted obs a.call a.initial reply) &&
      supplied.status == status && supplied.written == bytes do failCase "request or reply changed"
  let w := Effects.World.finite []
  for bad in [Host.Reply.mk (-4096) bytes,⟨9223372036854775808,bytes⟩,⟨status,0::bytes⟩] do
    if (HostLive.finish obs s w a bad).isSome then failCase "invalid EnvGet reply"
  let run := fun (steps fuel depth : Nat) =>
    let b : Budget := ⟨steps,depth⟩
    drive machine (Machine.engine obs) p f b fuel c ⟨Calls.boot f 6 s b,w,tape reply⟩
  let (steps,fuel) := if status == -2 then (8,8) else if status ≤ 0 then (12,14)
    else if status > (n : Int) then (14,16) else (14,17)
  let .success out := run steps fuel 2 | failCase "credential did not return at the exact budget"
  let answer := number result .I64
  let size := number n .Usize
  let raw := number status .I64
  let before := [encode key,encode bytes,raw,raw,size]
  let m := out.memory.calls
  unless out.value == answer && out.memory.world.history == [.env] &&
      out.state.ticks == steps && out.history.length == fuel && out.choices.length == fuel &&
      m.live.fid == 6 && m.saved.isEmpty && m.room == 1 && m.live.views == [0] &&
      m.live.back == [(1,some ⟨1,[]⟩)] && m.live.store.locals == before ++ [answer] &&
      Calls.finish p m answer do failCase s!"credential result at capacity {n} and status {status}"
  let some inside := out.history.find? (·.calls.live.fid == 5) | failCase "credential_size missing"
  let [saved] := inside.calls.saved | failCase "caller missing"
  let child := inside.calls.live
  unless saved.fid == 6 && saved.store.locals == before ++ [empty] &&
      child.dst == some 5 && child.views.isEmpty && child.back.isEmpty && inside.calls.room == 0 &&
      child.store.locals == [raw,size] ++ List.replicate 5 empty do failCase "helper arguments"
  let .rejected .limit 4 t := run (steps-1) fuel 2 | failCase "step limit"
  let .rejected .limit 4 u := run steps (fuel-1) 2 | failCase "fuel limit"
  let .rejected .limit 3 4 := run steps fuel 1 | failCase "depth limit"
  unless t == steps && u + 1 == steps do failCase "incorrect limit tick"

/-- Change the error literal and the viewed slice separately. Both edits
    remain well typed, but neither expresses the released contract. -/
private def contract (f : Func) : IO Unit := do
  unless StaticFlow.Credential.declared f do failCase "credential contract"
  let [c] := f.ensures | failCase "ensures"
  let .Binary .Or err bounds := c.prop.kind | failCase "disjunction"
  let .Binary .Eq ret code := err.kind | failCase "error clause"
  let err' := {err with kind := .Binary .Eq ret {code with kind := .Int "-21"}}
  let .Binary .And lo hi := bounds.kind | failCase "size clause"
  let .Binary .Le val len := hi.kind | failCase "upper bound"
  let .SeqLen seq := len.kind | failCase "length"
  let .View src := seq.kind | failCase "slice view"
  let seq' := {seq with kind := .View {src with kind := .Local 0}}
  let hi' := {hi with kind := .Binary .Le val {len with kind := .SeqLen seq'}}
  let bounds' := {bounds with kind := .Binary .And lo hi'}
  let change := fun a b => {f with ensures := [{c with prop := {c.prop with kind := .Binary .Or a b}}]}
  let edits := [change err' bounds,change err bounds',{f with ensures := []},{f with requires := [c]},
    {f with params := [⟨0,.Ref⟩,⟨1,.Ref⟩]},{f with ret := .Int .U64}]
  if edits.any StaticFlow.Credential.declared then failCase "changed credential declaration"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected tls.json"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless StaticFlow.Credential.verifyBytes bs do failCase "credential certificate"
  if StaticFlow.Credential.verifyBytes (bs ++ [10]) then failCase "extra byte"
  let some p := StaticFlow.WindowRows.decode bs | failCase "credential Core"
  let some f := p.fns[6]? | failCase "missing caller"
  let some g := p.fns[5]? | failCase "missing helper"
  unless p.package == "tls" && f.name.name == "credential" && g.name.name == "credential_size" &&
      StaticFlow.selection p [6,5] do failCase "call graph"
  contract f
  let some [env,_,_,call,_] := f.body | failCase "body"
  let .Call (some 5) (.Fn 5) [.Value (.Copy 3),.Value (.Copy 4)] [] := call.kind |
    failCase "helper call"
  let [⟨0,.Value⟩,⟨1,.Value⟩] := g.params | failCase "helper parameters"
  unless trials.length == 18 do failCase "credential coverage"
  for (n,status,result) in trials do runCase p f env.kind n status result
  IO.println (s!"TLS credential, {trials.length} exact returns, {2 * trials.length} short budgets, " ++
    s!"{trials.length} depth limits, {3 * trials.length} invalid replies, " ++
    "6 changed declarations and one extra byte rejected")
