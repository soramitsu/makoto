import HostEchoShutdown
import HostReadyInputs

open Makoto.S1 Schema Raw.Full EchoCounter EchoCounter.Accepted
open HostLive.Samples (failCase)
set_option autoImplicit false

private def checkCounter (f : Func) (s : Store) (count : Int) : IO Store := do
  let .ok t := tick f s | failCase "counter window"
  let wanted := min (count+1) top
  unless t.locals[22]? == some (EchoCounter.word wanted) &&
      t.locals[29]? == some (bit (decide (count < top))) &&
      t.locals[30]? == some (EchoCounter.word wanted) do failCase "wrong counter result"
  let .ok false := decision f t (wanted-1) | failCase "premature shutdown"
  let .ok true := decision f t wanted | failCase "completion missed"
  return t

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected echo.json"
  let bytes := (← IO.FS.readBinFile path).data.toList
  unless Accepted.verify bytes do failCase "entry, closure or atomic sites"
  let some p := HostLive.StaticFlow.WindowRows.decode bytes | failCase "Core"
  let some f := p.fns[10]? | failCase "main"
  let some d := f.locals[22]? | failCase "counter"
  let some code := f.body | failCase "body"
  let some init := code[20]? | failCase "counter init"
  let s : Store := {locals := List.replicate f.locals.length Raw.Full.empty}
  let .ok start := seed f s | failCase "seed"
  unless start.locals[22]? == some (EchoCounter.word 0) do failCase "nonzero seed"
  let mut current := start
  for n in [:64] do current ← checkCounter f current n
  let near := put start 22 (EchoCounter.word (top-1))
  let high ← checkCounter f near (top-1)
  let high' ← checkCounter f high top
  let .ok false := decision f high' (update .service top) | failCase "wrap at saturation"
  let initAt := fun n => {f with body := some (code.set 20
    {init with kind := .Let 22 (.Use (.Const (.Int n .U64)))})}
  let readonly := {f with locals := f.locals.set 22 {d with isMutable := false}}
  let bad := [initAt "1", initAt "18446744073709551615", readonly,
    {f with params := [⟨0,.Value⟩]}, {f with body := some (code.set 20 {init with site := 30})}]
  for wrong in bad do
    if Accepted.accepts wrong then failCase "invalid launch counter"
  let .error .invalid := tick readonly start | failCase "read-only writeback"
  let .error .invalid := tick f {locals := start.locals.take 29} | failCase "absent temporary"
  IO.println s!"Echo accepted counter seeded, 66 windows, 132 shutdown decisions and 1 wrap boundary checked."
  IO.println s!"Rejected {bad.length} source edits and 2 invalid runs."
