import HostFlowSelection
import HostReadyInputs

/-! Run every U8 argument through the original Files call site, then
    change the status of each preceding operation independently. An
    admitted ReadAt may write its whole window even on an error. -/
open Makoto.S1 Schema Raw Full HostLive HostLive.Samples
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def obs : Machine.Obs := fun _ _ => []

private structure Case where
  handle : Int
  write : Int
  read : Int
  close : Int
  byte : Fin 256

private def Case.nested (x : Case) : Bool :=
  x.handle > 0 && x.write == 1 && x.read == 1 && x.close == 0

private def Case.result (x : Case) : Int :=
  if x.handle < 0 then 1 else if x.nested && x.byte == 37 then 0 else 2

private def Case.replies (x : Case) : List Host.Reply :=
  ⟨x.handle,[]⟩ :: (if x.handle < 0 then [] else
    [⟨x.write,[]⟩, ⟨x.read,[x.byte]⟩, ⟨x.close,[]⟩])

private def tape (xs : List Host.Reply) : Machine.Tape obs := fun i a =>
  let r := xs[i]?.getD ⟨-1,[]⟩
  if ok : Host.Admitted obs a.call a.initial r then ⟨r,ok⟩
  else Host.fallback obs a.call a.initial

private def request (x : Case) (a : HostLive.Site) (i : Nat) : Bool :=
  let h := Actual.scalar .I64 x.handle
  let one := Actual.scalar .Usize 1
  match i with
  | 0 => a.op == .Temporary && a.actuals.isEmpty
  | 1 => a.op == .Write && a.actuals == [h,.shared [1,37,3],one,one]
  | 2 => a.op == .ReadAt && a.actuals == [h,.buffer 4 [7,7,7],one,one,.scalar .Usize 0]
  | 3 => a.op == .Close && a.actuals == [h]
  | _ => false

private def inspect (p : Schema.Program) (x : Case) (initial : Machine.Memory obs)
    (history : List (Machine.Memory obs)) : IO Unit := do
  let mut i := 0
  for s in initial::history, t in history do
    if s.world.history.length != t.world.history.length then
      let some f := p.fns[6]? | failCase "missing caller"
      let some code := f.body | failCase "missing body"
      let some site := [0,8,11,15][i]? | failCase "extra host request"
      let some stmt := code.find? (·.site == site) | failCase "missing host request"
      let some (_,a) := Machine.check p s.calls stmt.kind | failCase "preparation"
      let some r := x.replies[i]? | failCase "missing scripted reply"
      let actual := (s.tape 0 a).val
      unless request x a i && decide (Host.Admitted obs a.call a.initial r) &&
          r.status == actual.status && r.written == actual.written &&
          t.calls.live.store.locals[a.dst]? == some (number r.status .I64) do
        failCase s!"wrong arguments or reply at site {site}"
      let invalid : Int := [0,2,2,1][i]?.getD 0
      let wrong := if i == 2 then [] else [0]
      for bad in [Host.Reply.mk invalid r.written, ⟨r.status,wrong⟩] do
        if (HostLive.finish obs s.calls.live.store s.world a bad).isSome then
          failCase s!"invalid reply at site {site}"
      i := i+1
  unless i == x.replies.length do failCase "missing host request"

/-- Charged steps, driver transitions and final return site. -/
private def Case.budget (x : Case) : Nat × Nat × Nat :=
  if x.handle < 0 then (6,6,5)
  else if x.write != 1 then (27,32,36)
  else if x.read != 1 then (28,33,36)
  else if x.close != 0 then (29,34,36)
  else (34,39,36)

private def runCase (p : Schema.Program) (f : Func) (x : Case) : IO Unit := do
  let some s := Calls.prepare p f [] | failCase "arguments"
  let some c := Raw.beginAt machine p 6 | failCase "control"
  let depth := if x.nested then 2 else 1
  let initial := fun b => Machine.Memory.mk (Calls.boot f 6 s b) (Effects.World.finite []) (tape x.replies)
  let run := fun (steps fuel d : Nat) =>
    let b : Budget := ⟨steps,d⟩
    drive machine (Machine.engine obs) p f b fuel c (initial b)
  let (steps,fuel,site) := x.budget
  let .success out := run steps fuel depth | failCase "files did not return at the exact budget"
  let mem := out.memory.calls
  let locals := mem.live.store.locals
  unless out.value == number x.result .U8 && mem.live.fid == 6 && mem.saved.isEmpty &&
      out.memory.world.history == List.replicate x.replies.length .fs &&
      out.choices.length == fuel && out.history.length == fuel && out.state.ticks == steps &&
      Calls.finish p mem out.value do failCase "files result"
  inspect p x (initial ⟨steps,depth⟩) out.history
  if x.handle > 0 then
    unless locals[4]? == some (encode [7,x.byte,7]) do failCase "window changed"
  let inside := out.history.find? (·.calls.live.fid == 5)
  if x.nested then
    let some child := inside | failCase "expected was skipped"
    let arg := number x.byte.val .U8
    unless child.calls.live.store.locals[0]? == some arg && child.calls.live.dst == some 19 &&
        locals[18]? == some arg && locals[19]? == some (bit (x.byte == 37)) do
      failCase "expected argument or result"
    let .rejected .limit 30 28 := run steps fuel 1 | failCase "depth"
  else if inside.isSome || locals[19]? != some empty then failCase "unwanted call"
  let .rejected .limit i t := run (steps-1) fuel depth | failCase "steps"
  let .rejected .limit j u := run steps (fuel-1) depth | failCase "fuel"
  unless i == site && t == steps && j == site && u + 1 == steps do
    failCase "incorrect limit site or tick"

private def blocked : List Case := [
  ⟨-4095,1,1,0,37⟩,⟨1,-4095,1,0,37⟩,⟨1,0,1,0,37⟩,
  ⟨1,1,-4095,0,37⟩,⟨1,1,0,0,37⟩,⟨1,1,1,-4095,37⟩]

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected files.json"
  let p ← program path
  let some f := p.fns[6]? | failCase "missing files"
  let some g := p.fns[5]? | failCase "missing expected"
  unless p.package == "files" && f.name.name == "files" && g.name.name == "expected" &&
      StaticFlow.selection p [6,5] do failCase "call graph"
  let some code := f.body | failCase "missing files body"
  let some call := (gather code).find? (·.site == 30) | failCase "missing expected call"
  let .Call (some 19) (.Fn 5) [.Value (.Copy 18)] [] := call.kind | failCase "call shape"
  let [⟨0,.Value⟩] := g.params | failCase "expected parameters"
  let cases := blocked ++ (List.finRange 256).map fun b => Case.mk 9223372036854775807 1 1 0 b
  let nested := (cases.filter Case.nested).length
  let requests := (cases.flatMap Case.replies).length
  unless cases.length == 262 && nested == 256 && requests == 1045 do failCase "coverage"
  for x in cases do runCase p f x
  IO.println (s!"Files {nested} byte arguments, {cases.length - nested} bypasses, " ++
    s!"{cases.length} exact returns, {2 * cases.length} short budgets, {nested} depth limits, " ++
    s!"{2 * requests} invalid replies rejected")
