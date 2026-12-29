import EchoStatsTestRun
import HostReadyInputs

/-! Replay the nullary regression at both exact and extended budgets.
    Exercise absence of a proof for changed rows, histories and code. -/
open Makoto.S1 Schema Raw Full HostLive HostLive.Samples StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192

private def obs : Machine.Obs := fun _ _ => []
private def tape : Machine.Tape obs := fun _ a => Host.fallback obs a.call a.initial

private def run (p : Schema.Program) (f : Func) : IO Unit := do
  let some t := Calls.prepare p f [] | failCase "test slots"
  let some c := Raw.beginAt machine p 18 | failCase "test entry"
  let input : Calls.Oracle := fun _ => some 31
  let w := Effects.World.finite [some 32]
  let trial := fun depth steps fuel =>
    let b : Budget := ⟨steps,depth⟩
    drive machine (Machine.engine obs) p f b fuel c (LocalReplay.startMemory f 18 t b input w tape)
  for (depth,steps,fuel) in [(2,94,106),(9,200,300)] do
    let .success out := trial depth steps fuel | failCase "regression execution"
    unless out.value == Full.unit && out.state.ticks == 94 && out.history.length == 106 &&
        out.memory.world.history.isEmpty && out.memory.world.input 0 == some 32 &&
        out.memory.calls.input 0 == some 31 &&
        StatsTest.resumed (out.history.map (·.calls.live)) == StatsTest.expected do
      failCase "wrong result, caller frames, effects or timing"
  for (depth,steps,fuel) in [(1,94,106),(2,93,106),(2,94,105),(2,0,106),(2,94,0)] do
    let .rejected .limit .. := trial depth steps fuel | failCase "resource limit missed"

private def changed (p : Schema.Program) (f : Func) : IO Unit := do
  let some code := f.body | failCase "regression body"
  let some inc := code[2]? | failCase "first update"
  let some assertion := code[3]? | failCase "first assertion"
  let some later := code[5]? | failCase "second assertion"
  let .Call dst callee args gs := inc.kind | failCase "update operation"
  let change := fun i stmt => {f with body := some (code.set i stmt)}
  let twice := args.set 1 (.Value (.Const (.Int "2" .U64)))
  let edits := [{f with test := false}, {f with mayDiverge := true},
    change 2 {inc with kind := .Call dst callee twice gs},
    change 2 {inc with kind := .Call dst (.Fn 15) args gs},
    change 3 {assertion with kind := later.kind}, change 3 {assertion with site := 9}]
  for bad in edits do
    if StatsTest.verify {p with fns := p.fns.set 18 bad} then failCase "accepted regression edit"
  -- A false ghost assertion is erased by the interpreter. The independent
  -- generation check must reject it despite an unchanged execution.
  let bad := change 3 {assertion with kind := later.kind}
  let erased := {p with fns := p.fns.set 18 bad}
  unless (LocalReplay.entry erased 18 [] 94 106).any StatsTest.catches do
    failCase "changed ghost reached interpreter"
  let some log := LocalReplay.entry p 18 [] 94 106 | failCase "trace"
  let some prior := log.frames[4]? | failCase "initial counters"
  let altered := [{log with ticks := 93}, {log with value := Full.bit true},
    {log with frames := log.frames.drop 1}, {log with frames := log.frames.set 29 prior},
    {log with frames := log.frames.set 105 prior}]
  for bad in altered do
    if StatsTest.catches bad then failCase "accepted altered trace"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected echo.json"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless StatsTest.verifyBytes bs do failCase "regression certificate"
  let some p := WindowRows.decode bs | failCase "decode"
  let some f := p.fns[18]? | failCase "stats test"
  run p f
  changed p f
  IO.println "Echo 18 checked 8 claims at 11 resumed frames, 94 steps, 106 fuel, depth 2."
  IO.println "Confirmed 2 executions and 5 limits, rejected 6 source edits and 5 trace edits."
