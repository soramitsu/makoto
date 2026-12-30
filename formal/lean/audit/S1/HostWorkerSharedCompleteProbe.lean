import HostWorkerSharedComplete
import HostWorkerSignalReturn

/-! Apply the actual fetch-add continuation to unsigned counter
    values. Compare the local exit against the type-checking driver. -/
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
    (x y status : Int) : IO Nat := do
  let z := SharedEntry.seed f (tape status)
  let some q := Child.spawn p b z SharedEntry.duo x y | failTest "spawn"
  let some (true,v) := SharedEntry.receive p b q | failTest "negative receive"
  unless (store v).locals[11]? == some (number status .I64) do failTest "admitted reply"
  let some (.atomic 2 3 op) := WorkerTurn.finishAt b p v | failTest "fetch-add"
  let (.fetchAddWrap addend _) := op | failTest "operation"
  unless addend == EchoCounter.word 1 do failTest "increment"
  let values : List Int := [0,2^63,2^64-1]
  for old in values do
    let (w,advanced) := Tasks.Atomic.commit AtomicWords.add (EchoCounter.word old) op
    unless advanced == EchoCounter.word ((old+1) % (2:Int)^64) &&
        (store w).locals[35]? == some (EchoCounter.word old) &&
        w.data.host.world.history.length == 2 && w.ctrl.ticks == 20 do failTest "continuation"
    let some (last,target,rights) := SharedEntry.leave p b w | failTest "return"
    let ticks := if y == 0 then 27 else 28
    let some other := (if y == 0 then Continuous.endAt p b w else Continuous.Signal.finish p b w)
      | failTest "aligned driver"
    unless last.ticks == ticks && other.ticks == ticks && last.live.fid == 14 &&
        other.live.fid == 14 && last.saved.isEmpty && other.saved.isEmpty &&
        target == (if y == 0 then none else some 1) &&
        (rights 1).isNone && (rights 2).isNone do failTest "return projection"
    if (SharedEntry.leave p ⟨ticks-1,b.depth⟩ w).isSome then failTest "early return"
    if (SharedEntry.leave p b {w with aux := fun _ => none}).isSome then failTest "missing handles"
  return values.length

def main (args : List String) : IO Unit := do
  let [path] := args | failTest "expected reviewed Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := SharedEntry.inspect bs | failTest "program"
  let some (f,_) := EchoParent.Launch.inspect p | failTest "parent"
  let mut count := 0
  for y in ([0,1] : List Int) do
    for b in ([⟨27+y.toNat,2⟩,⟨100,5⟩] : List Raw.Budget) do
      for x in ([1,9223372036854775807] : List Int) do
        for status in ([-1,0] : List Int) do
          count := count + (← trial p f b x y status)
  IO.println s!"Echo shared worker checked {count} atomic continuations and both returns"
