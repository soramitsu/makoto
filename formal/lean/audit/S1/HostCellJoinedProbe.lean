import HostCellJoinedSchedule

open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Mutex Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo entry " ++ msg))

private def play (p : Schema.Program) (f : Schema.Func) (start : Joined.Phase)
    (o : Heap.Oracle) : IO Nat := do
  let mut state := start
  for n in [:64] do
    let .core c data := state | bad "unexpected phase"
    match Joined.next p f o c data with
    | .core y u => state := .core y u
    | .refused => bad "refused ordinary instruction"
    | .jobs (.running a) =>
      unless c.ticks == 28 && Raw.Full.place Raw.machine c.live.stack == 12 &&
          data.next == 0 && data.host.world.history.length == 3 do bad "wrong handoff"
      let .refused := Joined.next p f o {c with ticks := 27} data | bad "earlier clock"
      let .refused := Joined.next p f o {c with ticks := 64} data | bad "spent clock"
      let some (.live 10 worker) := a.tasks.read 1 | bad "main task"
      unless worker.ctrl.ticks == 28 && worker.data.host.world.history.length == 3 &&
        (store worker).locals[7]? == some (EchoLock.stats 0 0) do bad "lost data"
      let m := Race.system p (fun _ a => Host.fallback emptyObs a.call a.initial) o
      let mut table := a
      for _ in [:Race.turns o - 1] do
        let some u := Tasks.Selection.select m table 1 {grant := true} | break
        table := u
      let some (.live 10 q) := table.tasks.read 1 | bad "parent"
      if o 0 && o 1 then
        let .fault .limit := m.dispatch q | bad "missing cutoff"
      else
        let .ret v := m.dispatch q | bad "missing exit"
        unless v == number 2 .U8 do bad "status"
        let some cleaned := Lifetime.Retire.finish p id table | bad "cleanup"
        unless cleaned.after.refs.isEmpty && cleaned.after.cells.isEmpty &&
            cleaned.after.data.store.retired == (if o 0 then [1] else []) &&
            cleaned.cells.next == table.cells.next &&
            (List.range cleaned.cells.next).all (fun i => (cleaned.cells.read i).isNone) do
          bad "remaining cell"
        let broken := {table with cells := table.cells.put 1 none}
        if (Lifetime.Retire.finish p id broken).isSome then bad "missing mutex"
        if (Lifetime.Retire.finish p id {table with tasks := table.tasks.put 1 none}).isSome then
          bad "missing parent"
        unless n + 1 + Race.turns o == (if o 0 then 38 else 35) do bad "wrong exit time"
      return n+1
    | _ => bad "wrong task state"
  bad "missing switch"

def main (args : List String) : IO Unit := do
  let [file] := args | bad "reviewed Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,_) := Joined.timedVerify bs | bad "release"
  if Joined.tight p 30 || Joined.tight p 32 then bad "inexact switch"
  let some f := p.fns[10]? | bad "main entry"
  let some c := Raw.beginAt Raw.machine p 10 | bad "control"
  let some t := Calls.prepare p f [] | bad "frame"
  let some post := p.fns[5]?.bind (·.requires.head?) | bad "source clause"
  for g in [{f with ret := .Int .I8},{f with mayDiverge := false},
      {f with requires := [post]}, {f with ensures := [post]}] do
    if Joined.mainSlot {p with fns := p.fns.set 10 g} then bad "changed signature"
  if Joined.mainSlot {p with entry := some 7} then bad "changed entry"
  let some frame := p.fns[20]? | bad "parser"
  if Nested.After.Minimum.Prefix.verified {p with fns := p.fns.set 20 {frame with body := none}} then
    bad "absent parser"
  for k in [:4] do
    let o := fun i => if i == 0 then k % 2 == 1 else decide (k ≥ 2)
    let n ← play p f (Joined.entry f c t) o
    IO.println s!"Echo entry {k} switched after {n} transitions at tick 28."
