import HostTaskGrowthWhole
import HostTaskCyclePool

/-! Check the cursor, counter and exact charge on two longer paths.
    Start at the decoded entry before the ordinary setup. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root grant)
open Constructor.Entry.Dispatch.Rules.Levels
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo cycle " ++ msg))

private def pick (m : Mutex.Machine) (r : Mutex.Table) (yes : Bool) : IO Mutex.Table := do
  let some u := Tasks.Selection.select m r 1 {grant := yes} | bad "parent step"
  return u

private def trial (p : Schema.Program) : IO Unit := do
  let b := {root.budget with steps := 300}
  let a := {Growth.input with budget := b}
  let .handoff q := Entry.Dispatch.start p a | bad "handoff"
  let m := machine p b grant (Echo.choices p (Growth.connected p (Cycle.driver p grant b root.budget)))
  let some (.running firstPool) := Coverage.execute m (Tasks.initial 10 q) (List.replicate 7 (1,false))
    | bad "setup"
  for choices in [[true,true,false,false,true],[false,false,true,true,false]] do
    let mut r := firstPool
    let mut stamp : Cycle.Stamp := ⟨0,0,0⟩
    for choice in choices do
      let some (.live 10 parent) := r.tasks.read 1 | bad "caller"
      unless Cycle.atCopy parent == some stamp && stamp.fresh == r.tasks.next &&
          parent.ctrl.ticks == stamp.ticks && parent.data.host.world.history.length == stamp.history do
        bad "clock or cursor"
      unless (Cycle.atCopy {parent with ctrl.ticks := parent.ctrl.ticks+1}).isNone do bad "stale clock"
      let id := r.tasks.next
      r ← pick m r choice
      let some (.live 10 pending) := r.tasks.read 1 | bad "missing reply"
      if choice then
        let some (.live 14 _) := r.tasks.read id | bad "missing worker"
        unless r.tasks.next == id + 1 do bad "fresh id"
      else
        unless r.tasks.next == id && (r.tasks.read id).isNone do bad "denial"
      let stale := {pending with aux := setSlot pending.aux 35 (some (.optional (some (.task (id+1)))))}
      unless (Cycle.consume p b stale).isNone do bad "stale id"
      for _ in [0:5] do
        let some (.live 10 v) := r.tasks.read 1 | bad "lost caller"
        if Mutex.Accept.sharedCopy v then break
        r ← pick m r false
      stamp := stamp.next choice 0
      let some (.live 10 next) := r.tasks.read 1 | bad "no next caller"
      unless Cycle.atCopy next == some stamp && r.tasks.next == stamp.fresh do bad "next round"

def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let some p := WindowRows.decode (← IO.FS.readBinFile file).data.toList | bad "program"
  unless p.package == "echo" && p.entry == some 10 do bad "identity"
  trial p
  IO.println "Echo checked 10 launches and 2 five-round traces from Core. Refused 10 inconsistent clocks and 10 stale task ids."
