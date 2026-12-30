import WindowsServiceSource

/-! Exercise the decoded dispatcher and the first six turns of the
    metered scheduler. A silent host uses the actual fallback operation.
    Successful dispatch and short limits retain distinct clock and
    interpreter costs. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs inputsAt grant)
open Entry.Dispatch.Rules.Levels.Coverage
open Transcript.Startup
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Passage.Frontier.ListenerSteps.Balance.Handles
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (why : String) : IO α := throw (IO.userError why)

private def silent : Machine.Tape emptyObs :=
  fun _ site => Host.fallback emptyObs site.call site.initial

private def introPath (p : Schema.Program) (a : HostBox.Request emptyObs) : IO Unit := do
  let some f := p.fns[10]? | bad "missing main"
  let some c := Raw.beginAt Raw.machine p 10 | bad "control"
  let some t := Calls.prepare p f [] | bad "preparation"
  let mut z := c
  let mut v := HostBox.start a f t
  let eng := Entry.engine emptyObs a.oracle
  let names := eng.books v
  for k in [:32] do
    unless eng.shape p f v && eng.books v == names && v.next == a.next &&
        v.stock.length == a.fuel && k + Raw.rank a.budget z ≤ Raw.rank a.budget c &&
        z.ticks ≤ a.budget.steps do bad s!"prefix inventory at {k}"
    let short := Entry.refuel a k
    let .ordinary (.rejected .limit i ticks) := Entry.Dispatch.start p short | bad "short prefix"
    unless i == place Raw.machine z.live.stack && ticks == z.ticks do bad "changed stop"
    if k == 31 then
      let .error .invalid := effectAt Raw.machine eng p f v z.live.stack | bad "raw marker"
      let .switchAt w := Entry.one p f a z v | bad "constructor transition"
      unless w.ctrl.ticks == 28 && w.data.host.world.history.length == 3 &&
          (make p a.budget w).isSome && place Raw.machine w.ctrl.live.stack == 12 do
        bad "changed constructor state"
    else
      let .more y u := Entry.one p f a z v | bad "early handoff"
      z := y
      v := u

private def charged (p : Schema.Program) (a : HostBox.Request emptyObs)
    (returns : Bool) : IO Unit := do
  let n := if returns then 29 else 32
  let m := if returns then 27 else 29
  for depth in [0,3] do
    for fuel in [n-1,n,n+1] do
      for steps in [m-1,m,m+1] do
        let req := {a with budget := ⟨steps,depth⟩,fuel}
        let routed := Entry.Dispatch.start p req
        if depth == 0 || fuel < n || steps < m then
          let .ordinary (.rejected .limit site ticks) := routed | bad "missing limit"
          let .rejected .limit k cost := HostReserve.enter p req | bad "wrong ordinary fault"
          unless site == k && ticks == cost do bad "limit costs"
        else if returns then
          let .ordinary (.success out) := routed | bad "missing early return"
          unless out.value == number 1 .U8 && out.state.ticks == 27 && out.choices.length == 29 &&
              out.history.length == out.choices.length && out.memory.next == req.next do bad "return cost"
        else
          let .handoff w := routed | bad "missing handoff"
          let .rejected .invalid 12 29 := HostReserve.enter p req | bad "raw boundary charge"
          unless w.ctrl.ticks == 28 && w.data.next == req.next && w.data.stock.length == fuel do
            bad "changed handoff"

private def publication (p : Schema.Program) (steps : Nat) (first second : Bool) : IO Unit := do
  let o := fun i : Nat => (i == 17 && first) || (i == 18 && second)
  let pick := fun (_ : HostReserve.VC.Input) (j : Nat) => (j == 0 && !first) || (j == 1 && !second)
  let a := HostReserve.VC.actual {root with budget := ⟨steps,3⟩,next := 17} o (inputsAt 7)
  let .handoff w := Entry.Dispatch.start p a | bad "publication start"
  let one := if 29 < steps then first else !first
  let two := if 34 < steps then second else !second
  let m := Metered.current p pick 0 19 Raw.EchoBudget.worker a
  let .running r := (Tasks.initial 10 w : Entry.PoolState emptyObs) | bad "initial table"
  let mut pool := r
  for i in [:6] do
    let some (.live 10 q) := pool.tasks.read 1 | bad "missing scheduled parent"
    if !one && i == 2 || one && !two && i == 5 then
      let .ret status := m.dispatch q | bad s!"denial {steps}, {first}, {second}, {i}"
      unless status == number 2 .U8 do bad "denial value"
      return
    let some next := Tasks.Selection.select m pool 1 {} | bad s!"stalled {steps}, {first}, {second}, {i}"
    pool := next
  unless one && two && pool.cells.next == 3 do bad "publication"

def main (args : List String) : IO Unit := do
  let [dir] := args | bad "expected Windows Core directory"
  let bs := (← IO.FS.readBinFile (dir ++ "/echo.json")).data.toList
  let some p := Transcript.echo bs | bad "Echo Core"
  let parent := {root with next := 17}
  let fallback := HostReserve.VC.actual parent grant silent
  let .ordinary (.success ans) := Entry.Dispatch.read bs fallback | bad "silent dispatch"
  unless ans.value == number 1 .U8 do bad "fallback status"
  let normal := HostReserve.VC.actual parent grant (inputsAt 7)
  introPath p normal
  charged p normal false
  charged p (HostReserve.VC.actual parent (fun _ => false) (inputsAt (-1))) true
  for steps in [29,30,34,35] do
    for first in [false,true] do
      for second in [false,true] do
        publication p steps first second
  for badInput in [{normal with args := [number 1 .U8]}, {normal with fid := p.fns.length}] do
    let .ordinary (.rejected .invalid 0 0) := Entry.Dispatch.start p badInput | bad "bad caller"
  let some g := p.fns[24]? | bad "constructor"
  let changed := {p with fns := p.fns.set 24 {g with intrinsic := none}}
  let .ordinary (.rejected .invalid 12 29) := Entry.Dispatch.start changed normal | bad "changed target"
  IO.println "Echo silent return, 32 prefix inventories, 36 cost cases and 16 publication schedules passed."
  IO.println "Rejected two malformed callers and a missing constructor intrinsic."
