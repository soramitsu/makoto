import HostTaskRetryBody

/-! Exercise the listener with exact, insufficient and excessive
    advice, and edits to the actual branch and host declaration. -/
open Makoto.S1 Raw Retry
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo retry " ++ msg))

def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,l,_) := recognize bs | bad "listener"
  let some f := p.fns[10]? | bad "entry"
  let some code := f.body | bad "body"
  let k : Spine Window := [.block ⟨code,22⟩]
  let c : Config Window := ⟨⟨10,[],false,false⟩,[],0⟩
  let init := top c l k 54
  for n in [0,1,2,9,32,64] do
    let endAt := 54+n*10
    let path := repeatPath negative n
    let (.running,v) := run machine p ⟨endAt,3⟩ init path | bad "period"
    let [.loop loop .top false,.block w] := v.live.stack | bad "continuation"
    unless v.ticks == endAt && w.pc == 22 && loop.site == 32 && v.live.fid == 10 &&
      v.saved.isEmpty do bad "boundary"
    let (.abort .steps,u) := run machine p ⟨endAt,3⟩ init (path ++ [{condition := false}])
      | bad "overrun"
    unless u.ticks == endAt+1 do bad "overrun tick"
    if n > 0 then
      let (.abort .steps,z) := run machine p ⟨endAt-1,3⟩ init path | bad "early"
      unless z.ticks == endAt do bad "early tick"
  let start := [machine.start l.body]
  for path in [negative.dropLast,negative ++ [{condition := false}],
      negative.set 9 {condition := false},negative.set 0 {moreTasks := true}] do
    unless (scan p path start).isNone do bad "changed advice"
  let some stmt := l.body[6]? | bad "test"
  let .If cond [jump] other := stmt.kind | bad "edge"
  let edited := {stmt with kind := .If cond [{jump with kind := .Break 0}] other}
  unless (scan p negative [machine.start (l.body.set 6 edited)]).isNone do bad "break"
  let some host := p.fns[25]? | bad "host"
  if socket {p with fns := p.fns.set 25 {host with intrinsic := none}} then bad "callee"
  IO.println ("Echo listener returned to site 32 after 0, 1, 2, 9, 32 and 64 retries. " ++
    "Checked 11 clock limits and rejected 4 advice edits, a break and a changed callee.")
