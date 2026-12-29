import EchoManyTerminal

/-! Exercise the projected scheduler across three workers. The report stores
    are synthetic fixtures, and lock replies are obtained by running the
    decoded callback against the current shared cell before selection. -/
open Makoto.S1 Schema Raw Full Goal HostLive StaticFlow Worker Worker.Joint
open Tasks (mainId)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (why : String) : IO α :=
  throw (IO.userError ("Echo many " ++ why))

private def step (m : Driver) (r : Joint.Pool) (i : Nat)
    (answer : Tasks.Selection.Choice Full.Value := {}) : IO Joint.Pool := do
  let some u := Tasks.Selection.select m r i answer | bad s!"no transition for task {i}"
  return u

private def event (id k : Nat) : Capture.Event :=
  let data := List.replicate (k+1) (10:Int)
  let ack := List.replicate k (10:Int)
  let store := EchoReceive.put (EchoReceive.put Single.blank 16 (number (k+1) .U64)) 17 (number k .U64)
  ⟨id,store,⟨data,ack,k⟩⟩

private def tallyAt (r : Joint.Pool) (got sent n : Nat) :=
  Tasks.Selection.readCell r 1 .mutex 2 == some (tally got sent) &&
  Tasks.Selection.readCell r 2 .atomic 3 == some (EchoCounter.word n)

private def exits (m : Driver) (r : Joint.Pool) : Bool := Id.run do
  let some (.live 10 q) := r.tasks.read mainId | return false
  let .ret v := m.dispatch q | return false
  return v == number 0 .U8

def main (args : List String) : IO Unit := do
  let [path] := args | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := EchoReceive.decode bs | bad "decode"
  unless Single.checks p do bad "joint check"
  let some f := p.fns[10]? | bad "caller"
  let some atOp := EchoCounter.locations p | bad "atomic sites"
  let some point := EchoLock.locate p | bad "mutex site"
  let lockStmt := point.1
  let mut s := Many.initialParent 11 3
  let mut pool := (Single.pool 0).resume mainId 10 (Many.detached 0)
  let mut got := 0
  let mut sent := 0
  let mut n : Nat := 0
  let mut ids : List Nat := []
  for fd in [17,17,29] do
    if EchoParent.stops 3 n then bad "premature stop"
    let some (.live 10 parent) := pool.tasks.read mainId | bad "missing listener"
    let .parent := parent.phase | bad "wrong parent phase"
    let socket := EchoReceive.put s 27 (number fd .I64)
    let .ok up := EchoCounter.Accepted.tick f socket | bad "count tick"
    unless up.locals[22]? == some (number (n+1) .U64) && up.locals[5]? == some (number 11 .I64) &&
        up.locals[27]? == some (number fd .I64) && available up 44 do bad "poll slots"
    s := up
    let r := Many.rearm pool fd
    let id := r.tasks.next
    if ids.contains id then bad "worker id reuse"
    let e := event id (n+1)
    let c : Context := ⟨p,lockStmt,Single.cells,[e],⟨26,2⟩,26,blocked⟩
    let a : Tail := ⟨f,Listener.saved up 0,atOp,0,0⟩
    let m := Joint.service c a
    unless Capture.agrees p lockStmt 1 2 3 id e do bad "worker capture"
    if Capture.agrees p lockStmt 1 2 3 (id+1) e then bad "wrong worker accepted"
    let declined ← step m r mainId
    if (Tasks.Selection.select m declined id {}).isSome then bad "declined worker activated"
    let start ← step m r mainId {grant := true}
    let active ← step m start id
    let some old := Tasks.Selection.readCell active 1 .mutex 2 | bad "missing mutex"
    let some req := EchoLock.capture p lockStmt (EchoLockStep.worker 1 2 3 e.store) | bad "no operands"
    let .ok (value,v) := EchoLock.run p ⟨26,2⟩ 26 req old | bad "record callback"
    unless v == Full.unit do bad "callback result"
    let choice : Tasks.Selection.Choice Full.Value := {lock := some (fun _ => false,value,v)}
    if (Tasks.Selection.select m active id {}).isSome then bad "omitted lock reply"
    let wrong := active.replaceCell 1 (some ⟨.atomic,2,old⟩)
    if (Tasks.Selection.select m wrong id choice).isSome then bad "incorrect mutex kind"
    let report ← step m active id choice
    got := got + e.record.received.length
    sent := sent + e.record.acknowledged.length
    unless tallyAt report got sent n do bad "mutex tally"
    let closed ← step m report id {answer := some (number 0 .I64)}
    let counted ← step m closed id
    let woke ← step m counted id {answer := some Full.unit}
    let finished ← step m woke id
    let detached ← step m finished mainId
    if (Tasks.Selection.select m detached id {}).isSome then bad "reran completed worker"
    n := n + 1
    ids := ids ++ [id]
    unless tallyAt detached got sent n &&
        ids.all (fun i => Tasks.Selection.resultAt detached i 14 == some Full.unit) do
      bad "earlier worker or counter lost"
    pool := detached
    if EchoParent.stops 3 n then
      let shut ← step m pool mainId {answer := some (number 0 .I64)}
      let stale := shut.replaceCell 2 (some ⟨.atomic,3,EchoCounter.word (n-1)⟩)
      if exits m (← step m stale mainId) then bad "stale counter ended service"
      let poll ← step m shut mainId
      unless exits m poll && ids == [2,3,4] && n == 3 && got == 9 && sent == 6 do
        bad "terminal state"
      IO.println "Echo finite accepts: sockets=17,17,29 tasks=2,3,4 received=9 sent=6 completed=3 exit=0 controls=6"
      return
  bad "missed stop"
