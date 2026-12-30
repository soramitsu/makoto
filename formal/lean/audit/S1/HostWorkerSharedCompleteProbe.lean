import HostWorkerSharedTwoTurns

/-! Apply the actual fetch-add continuation to unsigned counter
    values. Compare the local exit against the type-checking driver. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Mutex Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Continuous.Duration
open Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
set_option autoImplicit false
set_option maxRecDepth 8192

private def failTest {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("shared worker " ++ msg))

private def tape (status : Int) : HostLive.Machine.Tape emptyObs := fun i site =>
  let reply : Host.Reply := if i == 0 then ⟨status,List.replicate 4096 90⟩ else ⟨-2,[]⟩
  if ok : Host.Admitted emptyObs site.call site.initial reply then ⟨reply,ok⟩
  else Host.fallback emptyObs site.call site.initial

private def trial (p : Schema.Program) (f : Schema.Func) (b : Raw.Budget)
    (x y status : Int) : IO Nat := do
  let z := SharedEntry.seed f (tape status)
  let some q := Child.spawn p b z SharedEntry.duo x y | failTest "spawn"
  let some (true,v) := SharedEntry.receive p b q | failTest "negative receive"
  unless (store v).locals[11]? == some (number status .I64) do failTest "admitted reply"
  let some (.atomic 2 3 op) := WorkerTurn.finishAt b p v | failTest "fetch-add"
  let (.fetchAddWrap addend _) := op | failTest "operation"
  unless addend == EchoCounter.word 1 do failTest "increment"
  let driver := Interrupt.driver p 3 57 20 b (Continuous.Rounds.model p b)
  let .atomic 2 3 (.fetchAddWrap one again) := driver.dispatch v | failTest "scheduled fetch-add"
  unless one == EchoCounter.word 1 do failTest "scheduled increment"
  let values : List Int := [0,2^63,2^64-1]
  for old in values do
    let (w,advanced) := Tasks.Atomic.commit AtomicWords.add (EchoCounter.word old) op
    unless advanced == EchoCounter.word ((old+1) % (2:Int)^64) &&
        (store w).locals[35]? == some (EchoCounter.word old) &&
        w.data.host.world.history.length == 2 && w.ctrl.ticks == 20 do failTest "continuation"
    let after := again (EchoCounter.word old)
    unless (store after).locals[35]? == some (EchoCounter.word old) &&
        after.ctrl.ticks == w.ctrl.ticks do failTest "scheduled slot"
    let .ret _ := driver.dispatch after | failTest "scheduled exit"
    let some (last,target,rights) := SharedEntry.leave p b w | failTest "return"
    let ticks := if y == 0 then 27 else 28
    let some other := (if y == 0 then Continuous.endAt p b w else Continuous.Signal.finish p b w)
      | failTest "aligned driver"
    unless last.ticks == ticks && other.ticks == ticks && last.live.fid == 14 &&
        other.live.fid == 14 && last.saved.isEmpty && other.saved.isEmpty &&
        target == (if y == 0 then none else some 1) &&
        (rights 1).isNone && (rights 2).isNone do failTest "return projection"
    let complete := if y == 0 then Continuous.endAt p else Continuous.Signal.finish p
    let short : Raw.Budget := ⟨ticks-1,b.depth⟩
    if (SharedEntry.leave p short w).isSome || (complete short w).isSome then
      failTest "early return"
    if (complete {b with depth := b.depth+1} w).isSome then failTest "wrong stack depth"
    if (complete b {w with aux := fun _ => none}).isSome then failTest "unpaid drops"
    let posted := Continuous.Signal.posted p ⟨24,b.depth⟩ w
    if y == 0 then
      if posted.isSome then failTest "unexpected wake"
    else
      let some (sent,m) := posted | failTest "missing wake"
      unless sent.ticks == 24 && sent.live.fid == 7 do failTest "post position"
      if (Continuous.Signal.posted p ⟨23,b.depth⟩ w).isSome ||
          (Continuous.Signal.retire p short w sent m).isSome then failTest "short post or retire"
    if (SharedEntry.leave p b {w with aux := fun _ => none}).isSome then failTest "missing handles"
  return values.length

def main (args : List String) : IO Unit := do
  let [path] := args | failTest "expected reviewed Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := SharedEntry.inspect bs | failTest "program"
  let some (f,_) := EchoParent.Launch.inspect p | failTest "parent"
  unless SharedEntry.statusTypes p do failTest "receive declarations"
  let some g := p.fns[7]? | failTest "worker"
  for i in [12,13] do
    let some field := g.locals[i]? | failTest "missing declaration"
    for wrong in [{field with ghost := true}, {field with ty := .Unit}] do
      let changed := {g with locals := g.locals.set i wrong}
      if SharedEntry.statusTypes {p with fns := p.fns.set 7 changed} then
        failTest "wrong status declaration"
  let mut count := 0
  for y in ([0,1] : List Int) do
    for b in ([⟨27+y.toNat,2⟩,⟨100,5⟩] : List Raw.Budget) do
      for x in ([1,9223372036854775807] : List Int) do
        for status in ([-1,0] : List Int) do
          count := count + (← trial p f b x y status)
  IO.println s!"Echo shared worker checked {count} scheduled increments and both returns"
