import HostCellRelayEntry

/-! Replay the admitted closure and every placement of the parent
    conversion around its worker actions. Inspect the registry at
    each boundary, including the last live slot and unit exit. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Mutex Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo closure " ++ msg))

private def step (m : Mutex.Machine) (r : Mutex.Table) (i : Nat) : IO Mutex.Table := do
  let some u := Tasks.Selection.select m r i {grant := true} | bad s!"stalled task {i}"
  return u

private def tape (n : Int) : Race.Tape := fun i a =>
  let reply : Host.Reply := if i == 0 then ⟨n,List.replicate 4096 10⟩ else ⟨0,[]⟩
  if ok : Host.Admitted emptyObs a.call a.initial reply then ⟨reply,ok⟩
  else Host.fallback emptyObs a.call a.initial

private def shares (r : Mutex.Table) (k : Nat) : IO Unit := do
  let view := Accept.Owners.view (fun i => i+20)
  unless view.count r.tasks 21 == k && view.count r.tasks 22 == k do bad "reference counts"

private def live (r : Mutex.Table) (id tick : Nat) : IO Mutex.Start := do
  let some (.live 14 q) := r.tasks.read 2 | bad "worker slot"
  unless q.ctrl.live.fid == id && q.ctrl.ticks == tick do bad "worker control"
  let some (.shared (.mutex 1)) := q.aux 1 | bad "lost mutex"
  let some (.shared (.atomic 2)) := q.aux 2 | bad "lost counter"
  shares r 2
  return q

private def checkChild (p : Schema.Program) (child : Mutex.Start) : IO Unit := do
  let some initialCall := Child.enter p root.budget child | bad "closure admission"
  unless initialCall.ctrl.live.fid == 7 && initialCall.ctrl.ticks == 1 do bad "initial call"
  for i in [1,2] do
    for slot in [none,child.aux (3-i)] do
      let wrong := {child with aux := setSlot child.aux i slot}
      if (Child.enter p root.budget wrong).isSome then bad "edited capture"
  for i in [7,14] do
    let some f := p.fns[i]? | bad "missing definition"
    let wrong := {p with fns := p.fns.set i {f with body := none}}
    if (Mutex.Accept.inspect wrong).isSome then bad "missing body"

private def trial (p : Schema.Program) (s : Mutex.Chain) (n : Int) : IO Unit := do
  let m := Race.system p (tape n) grant
  let mut r := s.firstPool
  for _ in [:8] do r ← step m r 1
  let child ← live r 14 0
  if n == -1 then checkChild p child
  let turns := if n ≤ 0 then 3 else 2
  for j in [:turns+1] do
    let mut a := r
    for i in [:turns+1] do
      if i == j then
        a ← step m a 1
        let some (.live 10 parent) := a.tasks.read 1 | bad "no parent"
        let .fault .limit := m.dispatch parent | bad "parent did not stop"
        shares a (if i == 3 then 1 else 2)
      if i == 0 then
        a ← step m a 2
        let q ← live a 7 1
        unless (WorkerTurn.first (Positive.withTape q (tape n))).status == n do bad "reply"
      if i == 1 then
        a ← step m a 2
        let q ← live a 7 (if n ≤ 0 then 20 else 22)
        if n ≤ 0 then
          unless (WorkerTurn.quietExit p q).isSome do bad "local release"
          let wrong := {q with aux := setSlot q.aux 1 none}
          if (WorkerTurn.quietExit p wrong).isSome then bad "missing right"
        else
          let .fault .limit := m.dispatch q | bad "worker did not stop"
      if i == 2 && n ≤ 0 then
        a ← step m a 2
        let some (.done 14 v) := a.tasks.read 2 | bad "lost unit"
        unless v == Full.unit do bad "wrong result"
        shares a 1
    let value := EchoCounter.word (if n ≤ 0 then 1 else 0)
    unless Tasks.Selection.readCell a 2 .atomic 3 == some value do bad "wrong counter"
    for i in [1,2,3] do
      if (Tasks.Selection.select m a i {}).isSome then bad "unexpected continuation"

def main (args : List String) : IO Unit := do
  let [file] := args | bad "expected reviewed Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,s) := Relay.Entry.inspect bs | bad "reviewed input"
  if (Relay.Entry.inspect (bs.take 64)).isSome then bad "truncated Core"
  for n in [-1,0,1,4096] do trial p s n
  IO.println "Echo closure checked 14 schedules, 4 capture edits, 2 missing bodies and 8 release refusals."
