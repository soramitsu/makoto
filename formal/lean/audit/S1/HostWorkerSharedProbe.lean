import HostWorkerSharedProgram

/-! Feed live captures and admitted replies through the two decoded
    functions at the minimum budget and a larger one. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Mutex Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Continuous.Duration
set_option autoImplicit false
set_option maxRecDepth 8192

private def failTest {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("shared worker " ++ msg))

private def tape (status : Int) : HostLive.Machine.Tape emptyObs := fun i site =>
  let reply : Host.Reply := if i == 0 then ⟨status,List.replicate 4096 90⟩ else ⟨-2,[]⟩
  if ok : Host.Admitted emptyObs site.call site.initial reply then ⟨reply,ok⟩
  else Host.fallback emptyObs site.call site.initial

private def trial (p : Schema.Program) (f : Schema.Func) (b : Raw.Budget)
    (x y status : Int) : IO Unit := do
  let z := SharedEntry.seed f (tape status)
  let some q := Child.spawn p b z SharedEntry.duo x y | failTest "spawn"
  unless capture q == some (x,y) do failTest "arguments"
  let some w := activate p b q | failTest "activation"
  unless (SharedEntry.reply w x).status == status do failTest "unadmitted reply"
  let some (done,v) := SharedEntry.receive p b q | failTest "receive"
  let some (.shared (.mutex 1)) := v.aux 1 | failTest "mutex"
  let some (.shared (.atomic 2)) := v.aux 2 | failTest "atomic"
  let [caller] := v.ctrl.saved | failTest "caller"
  let ticks := if done then 17 else 22
  let words := (store v).locals
  unless done == decide (status ≤ 0) && v.ctrl.ticks == ticks &&
      caller.fid == 14 && v.ctrl.live.fid == 7 &&
      words[0]? == some (number x .I64) && words[3]? == some (number y .U64) &&
      words[11]? == some (number status .I64) && v.data.host.world.history.length == 1 do
    failTest "projection"
  if done then
    let some (.atomic 2 3 _) := WorkerTurn.finishAt b p v | failTest "fetch-add"
    if (WorkerTurn.finishAt ⟨19,b.depth⟩ p v).isSome then failTest "early fetch-add"
  if (SharedEntry.receive p ⟨ticks-1,b.depth⟩ q).isSome then failTest "early receive"
  if (activate p ⟨0,b.depth⟩ q).isSome then failTest "early activation"
  if (activate p b {q with aux := fun _ => none}).isSome then failTest "lost handles"

def main (args : List String) : IO Unit := do
  let [path] := args | failTest "expected reviewed Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := SharedEntry.inspect bs | failTest "program"
  let some (f,_) := EchoParent.Launch.inspect p | failTest "parent"
  let mut count := 0
  for b in ([⟨22,2⟩,⟨100,5⟩] : List Raw.Budget) do
    for x in ([1,17,9223372036854775807] : List Int) do
      for y in ([0,1] : List Int) do
        for status in ([-1,0,1,4096] : List Int) do
          trial p f b x y status
          count := count + 1
    for (x,y) in ([(0,0),(-1,1),(9223372036854775808,0),(1,2)] : List (Int × Int)) do
      if let some q := Child.spawn p b (SharedEntry.seed f (tape 0)) SharedEntry.duo x y then
        if (activate p b q).isSome then failTest "invalid capture"
  IO.println s!"Echo shared worker checked {count} first receives and rejection controls"
