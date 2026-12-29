import HostCellFiniteParkRetire

/-! Use the service continuation reached in the actual task table
    for both event orders. The cooperative branch explicitly supplies
    more steps than the original 128-tick scheduler. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Mutex Accept
open Mutex.Accept.Finite
set_option autoImplicit false
set_option maxRecDepth 8192

private def failTest {α : Type} (why : String) : IO α :=
  throw (IO.userError ("finite park " ++ why))

private def select (m : Mutex.Machine) (r : Mutex.Table) (i : Nat) : IO Mutex.Table := do
  let some t := Tasks.Selection.select m r i {grant := true} | failTest s!"task {i}"
  return t

private def trial (p : Schema.Program) (u q : Mutex.Start) : IO Nat := do
  let b : Budget := ⟨138,3⟩
  let mut paths := 0
  for now in [0,Cooperative.never,Cooperative.never+1] do
    for order in [Park.Order.permitFirst,.parkFirst] do
      let some ⟨status,.returned node⟩ := Park.play p b u q now (-125) (-110) order
        | failTest "cooperative park"
      unless status.id == 1 && !status.permit && status.wake.isNone && status.wait == .ready &&
          node.ctrl.ticks == 129 && place Raw.machine node.ctrl.live.stack == 73 &&
          (store node).locals[46]? == some (EchoCounter.word 0) &&
          (store node).locals[47]? == some (bit false) &&
          (store node).locals[48]? == some (number 0 .I64) do failTest "lost wake or stale destination"
      paths := paths+1
  return paths

private def controls (p : Schema.Program) (u q : Mutex.Start) : IO Unit := do
  let b : Budget := ⟨129,3⟩
  let calls := HostLive.Machine.put q.data.host.calls (EchoCounter.put (store q) 3 (EchoCounter.word 2))
  let wrong := WorkerTurn.install q q.ctrl {q.data.host with calls}
  let full := Mutex.movedTo u u.ctrl (EchoCounter.put (store u) 48 (number 42 .I64))
  let some g := p.fns[37]? | failTest "missing park declaration"
  let bad := {p with fns := p.fns.set 37 {g with intrinsic := none}}
  for order in [Park.Order.permitFirst,.parkFirst] do
    for (program,lim,parent,worker) in [(p,Finite.budget,u,q),(p,b,full,q),(bad,b,u,q),(p,b,u,wrong)] do
      if (Park.play program lim parent worker 0 (-125) (-110) order).isSome then
        failTest "bad budget, slot, declaration or worker"
    unless (Park.play p b u q 0 (-89) (-60) order).isSome do failTest "exact budget"

def main (args : List String) : IO Unit := do
  let [path] := args | failTest "expected Echo Core"
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some (p,f,s,_,_,g) := Detach.check bytes | failTest "parent"
  unless (Finite.serviceCheck bytes).isSome && Park.declaration p do failTest "worker or declaration"
  let some (_,u) := Detach.cut p f g 0 | failTest "site 72"
  let m := Finite.full p f
  let mut start := s.firstPool
  for _ in [:7] do start ← select m start 1
  let mut paths := 0
  for traceIds in [[1,2],[2,1]] do
    let mut r := start
    for i in traceIds do r ← select m r i
    let some (.live 10 parent) := r.tasks.read 1 | failTest "missing parent"
    unless parent.ctrl.ticks == 126 && (store parent).locals[46]? == some (EchoCounter.word 0) &&
        Tasks.Selection.readCell r 2 .atomic 3 == some (EchoCounter.word 0) do failTest "early load"
    let inc ← select m r 2
    let some (.live 14 q) := inc.tasks.read 2 | failTest "missing worker"
    if (Retire.project id inc).isSome then failTest "worker still live"
    let closed ← select m inc 2
    let some (.done 14 status) := closed.tasks.read 2 | failTest "missing return"
    unless status == Raw.Full.unit &&
        Tasks.Selection.readCell closed 2 .atomic 3 == some (EchoCounter.word 1) do
      failTest "missing increment"
    let some (.live 10 saved) := closed.tasks.read 1 | failTest "saved parent"
    unless (store saved).locals[46]? == some (EchoCounter.word 0) do failTest "load overwritten"
    let some removed := Retire.project id closed | failTest "worker-complete projection"
    unless removed.next == 3 && (removed.read 1).isNone && (removed.read 2).isNone &&
        (Retire.project (fun _ => 1) closed).isNone do failTest "residual registry"
    paths := paths + (← trial p u q)
    controls p u q
  IO.println s!"Echo finite park passed {paths} wake paths across 2 early polls, 2 orders and 3 clock values."
  IO.println "Both orders resumed at tick 129 and refused a short budget, busy slot, changed call or wrong task."
