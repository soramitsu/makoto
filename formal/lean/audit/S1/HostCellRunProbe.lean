import HostCellRunFork

/-! Rebuild the second round of advice from the real ordinary effects.
    Exercise every smaller initial step limit and changes at the loop. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Mutex Accept
open HostReserve.VC.Package.Echo.Parent (grant root)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (why : String) : IO α :=
  throw (IO.userError ("Echo second accept " ++ why))

private def advice (p : Schema.Program) (f : Schema.Func) (q : Mutex.Start) : IO Fuel.Tape := do
  let mut path : Mutex.Start × Fuel.Tape := (q,[])
  for i in Again.sites do
    let atNode := path.1
    let .ok d := effectAt machine (generic grant) p f atNode.data atNode.ctrl.live.stack | bad "reply"
    let some u := runPathAt Again.budget p f [i] atNode | bad "ordinary step"
    path := (u,path.2 ++ [d.advice])
  unless Again.poised path.1 do bad "missing second socket"
  return path.2 ++ List.replicate EchoShared.launch.length ({} : Raw.Advice)

private def walk (m : Mutex.Machine) (yes : Bool) (r : Mutex.Table)
    (j k : Nat) : Nat → IO Nat
  | 0 => bad "continued past the final turn"
  | fuel+1 => do
    let expected : Int := (if j ≥ 2 then 1 else 0) + (if k ≥ 2 then 1 else 0)
    unless Tasks.Selection.readCell r 2 .atomic 3 == some (EchoCounter.word expected) do
      bad "lost update"
    let some (.live 10 q) := r.tasks.read 1 | bad "parent missing"
    let .fault .limit := m.dispatch q | bad "parent budget"
    if (Tasks.Selection.select m r 1 {}).isSome then bad "parent continued"
    let mut leaves := 0
    for id in [2,3] do
      let n := if id == 2 then j else k
      let u := Tasks.Selection.select m r id {}
      if (id == 3 && !yes) || n == 3 then
        if u.isSome then bad "finished or absent task ran"
        if n == 3 then
          match r.tasks.read id with
          | some (.done 14 result) => unless result == Raw.Full.unit do bad "result"
          | _ => bad "unfinished worker"
      else
        let some v := u | bad s!"missing turn {id} at {j}/{k}"
        let a ← walk m yes v (if id == 2 then j+1 else j) (if id == 3 then k+1 else k) fuel
        leaves := leaves + a
    return if leaves == 0 then 1 else leaves

def main (files : List String) : IO Unit := do
  let [file] := files | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,s,next,last,_) := Again.check bs | bad "check"
  let some (_,header,_,z,_) := Accept.inspect p | bad "start"
  let some f := p.fns[10]? | bad "function"
  let some (_,endAt) := Post.validate p z (some 2) | bad "detach"
  let start := Post.continued z (some 2) endAt
  let ys ← advice p f start
  let some (c,xs) := Fuel.tape p grant s header | bad "prefix"
  let all := xs ++ Fuel.toLimit (some 2) ++ Fuel.suffix (some 2) ++ ys
  unless all.length == 106 && next.ctrl.ticks == 79 && last.ctrl.ticks == 84 &&
      last.data.host.world.history.length == 5 do bad "cursor"
  for ticks in [:84] do
    let stopped := Raw.run machine p {root.budget with steps := ticks} c all
    let .abort .steps := stopped.1 | bad s!"continued under limit {ticks}"
    unless stopped.2.ticks == ticks+1 do bad "incorrect charge"
  for ticks in [84,85,1024] do
    let (.running,u) := Raw.run machine p {root.budget with steps := ticks} c all | bad "replay"
    unless place machine u.live.stack == 55 && u.ticks == 84 do bad "wrong second reply boundary"
  for i in [:Again.sites.length] do
    if (runPathAt Again.budget p f (Again.sites.set i 99) start).isSome then bad "changed site"
  for i in [12,17] do
    let calls := HostLive.Machine.put start.data.host.calls
      (EchoReceive.put (CellStep.store start) i (number 1 .U64))
    let edit := {start with data := {start.data with host := {start.data.host with calls}}}
    if (Again.resume p f edit).isSome then bad "overlapping reference"
  let m := Again.host p grant
  let mut pool := s.firstPool
  for i in [:9] do
    let some moved := Tasks.Selection.select m pool 1 {grant := true} | bad s!"lost parent {i}"
    pool := moved
  for order in [[],[2],[2,2],[2,2,2]] do
    let mut before := pool
    for i in order do
      let some u := Tasks.Selection.select m before i {grant := true} | bad "worker step"
      before := u
    for yes in [false,true] do
      let some u := Tasks.Selection.select m before 1 {grant := yes} | bad "fork"
      if order.isEmpty then
        let leaves ← walk m yes u 0 0 7
        unless leaves == (if yes then 20 else 1) do bad "worker orders"
      let some (.live 10 parent) := u.tasks.read 1 | bad "parent"
      let some (.shared (.mutex 1)) := parent.aux 12 | bad "mutex"
      let some (.shared (.atomic 2)) := parent.aux 17 | bad "counter"
      unless parent.ctrl.ticks == 84 && u.tasks.next == (if yes then 4 else 3) &&
          (u.tasks.read 3).isSome == yes do bad "wrong new task"
      unless Tasks.Selection.readCell u 2 .atomic 3 ==
          some (EchoCounter.word (if 2 ≤ order.length then 1 else 0)) do bad "counter value"
      if yes then
        match u.tasks.read 3 with
        | some (.live 14 task) =>
          unless task.ctrl.ticks == 0 && task.data.host.world.history.length == 5 do bad "worker"
        | _ => bad "missing worker"
      match u.tasks.read 2 with
      | some (.live 14 old) =>
        unless [0,1,20][order.length]? == some old.ctrl.ticks do bad "lost worker position"
      | some (.done 14 v) => unless v == Raw.Full.unit && order.length == 3 do bad "wrong return"
      | _ => bad "changed worker"
  IO.println "Echo workers: all 20 two-worker shuffles and the single-worker order completed."
  IO.println "Echo second fork: grant and refusal at 4 first-worker positions, task 3 fresh."
  IO.println "Echo second accept: 106 transitions, 84 ticks, 2 accepts, 5 host events, site 55."
  IO.println "Echo second accept rejected 84 short budgets, 19 site edits and 2 occupied slots."
