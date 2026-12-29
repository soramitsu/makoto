import HostTaskClockRenewListener

/-! Vary the entry clock independently of the listener. Exercise
    both continuations, two publications and failed selections. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo renewal " ++ msg))

private def review (p : Schema.Program) (n slice : Nat) : IO Unit := do
  let a := Entry.recap Clock.packet n
  let .handoff q := Entry.Dispatch.start p a | bad "handoff"
  let m := machine p a.budget a.oracle (Clock.renew p Clock.packet 57 slice root.budget)
  let some first@(.running r) := execute m (Tasks.initial 10 q) (List.replicate 7 (1,false))
    | bad "seven selections"
  let some (.live 10 u) := r.tasks.read 1 | bad "missing listener"
  unless u.ctrl.ticks == 57 && u.data.next == 2 && r.tasks.next == 2 &&
      r.cells.next == 3 && Mutex.Accept.sharedCopy u do bad "changed launch"
  if (execute m first [(2,false)]).isSome then bad "early worker"
  for yes in [true,false] do
    let reply := execute m first [(1,yes)]
    if slice < 5 then
      let some (.fault .limit) := reply | bad s!"short slice {n} {slice}"
    else
      let some (.running t) := reply | bad "no continuation"
      let some (.live 10 v) := t.tasks.read 1 | bad "missing continuation"
      unless v.ctrl.ticks == 62 && v.ctrl.ticks ≤ Clock.allowedUntil 57 slice u &&
          t.tasks.next == (if yes then 3 else 2) do bad "spawn cost"
      if yes then
        let some (.live 14 c) := t.tasks.read 2 | bad "missing worker"
        unless c.ctrl.ticks == 0 do bad "worker clock"
      else if (t.tasks.read 2).isSome then bad "worker after refusal"
      let some (.running after) := execute m (.running t) [(1,false)] | bad "conversion"
      let some (.live 10 w) := after.tasks.read 1 | bad "missing result"
      unless w.ctrl.ticks == 64 do bad "conversion clock"
  if slice < 22 then return
  let some (.running t) := execute m first [(1,true),(1,false),(1,false),(1,true)]
    | bad s!"no second issue {n} {slice}"
  let some (.live 14 _) := t.tasks.read 2 | bad "lost first worker"
  let some (.live 14 _) := t.tasks.read 3 | bad "lost second worker"
  let some (.live 10 v) := t.tasks.read 1 | bad "lost parent"
  let some (.optional (some (.task 3))) := v.aux 35 | bad "reply id"
  unless v.ctrl.ticks == 84 && t.tasks.next == 4 do bad "second offer"

def main (args : List String) : IO Unit := do
  let [path] := args.filter (·.endsWith "echo.json") | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some (p,_) := Clock.setup bs Clock.packet | bad "setup"
  let .ordinary (.rejected .limit ..) := Entry.Dispatch.start p (Entry.recap Clock.packet 28)
    | bad "premature handoff"
  for n in [29,57,128,4096] do
    for slice in [0,1,4,5,22] do review p n slice
  IO.println ("Echo renewal compared 4 entry clocks and 5 service slices. Kept 24 short offers " ++
    "and 1 ordinary limit, checked 16 replies and conversions and 4 pairs of live workers.")
