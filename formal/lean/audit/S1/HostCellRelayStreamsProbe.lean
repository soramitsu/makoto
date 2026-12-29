import HostCellRelayStreams

/-! Change the unread suffix after the accept reply. Replay both
    parent orders with independent positive and quiet worker tapes.
    Changing the issued accept reply must prevent the checked launch. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs inputsAt grant)
open Relay.Entry.Suffix (route)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo unread tape " ++ msg))

private def stream (socket tail : Int) : Race.Tape := fun n site =>
  inputsAt (if n < 3 then 1 else if n == 3 then socket else tail) n site

private def worker (n : Int) : Race.Tape := fun i a =>
  let reply : Host.Reply := if i == 0 then ⟨n,List.replicate 4096 10⟩ else ⟨0,[]⟩
  if ok : Host.Admitted emptyObs a.call a.initial reply then ⟨reply,ok⟩
  else Host.fallback emptyObs a.call a.initial

private def step (m : Mutex.Machine) (a : Mutex.Table) (i : Nat) (yes := true) :
    IO Mutex.Table := do
  let some next := Tasks.Selection.select m a i {grant := yes} | bad s!"stalled task {i}"
  return next

private def published (p : Schema.Program) (stream : Race.Tape) : IO Mutex.Table := do
  let a := Entry.Transcript.input grant stream
  let some q := Entry.enter p a | bad "initial handoff"
  let .running pool := Tasks.initial (V := Full.Value) (F := Full.Fault) a.fid q | bad "initial pool"
  let service := Race.system p stream grant
  let setup := Constructor.Echo.run p grant {service with dispatch := fun _ => .fault .invalid}
  let mut r := pool
  for _ in [:6] do r ← step setup r 1
  return r

private def retained (r : Mutex.Table) (i : Nat) (site : HostLive.Site) (answer : Int) : IO Unit := do
  let some (.live _ q) := r.tasks.read i | bad "live task"
  unless (q.data.host.tape 0 site).val.status == answer do bad "stale suffix"

private def routed (p : Schema.Program) (site : HostLive.Site) (tail : Int) : IO Unit := do
  let r ← published p (stream 1 tail)
  retained r 1 site 1
  for n in [0,1] do
    let m := Race.system p (worker n) grant
    let a ← step m r 1
    retained a 1 site tail
    let deny ← step m a 1 false
    retained (← step m deny 1) 1 site tail
    if (deny.tasks.read 2).isSome then bad "refusal started worker"
    let fork ← step m a 1
    retained fork 1 site tail
    retained fork 2 site tail
    for parentFirst in [false,true] do
      let active ← if parentFirst then step m fork 1 else pure fork
      let live ← step m active 2
      retained live 2 site tail
      let pair ← if parentFirst then pure live else step m live 1
      retained pair 1 site tail
      let activeWorker ← step m pair 2
      let some (.live 14 w) := activeWorker.tasks.read 2 | bad "lost service"
      if n == 0 then
        let done ← step m activeWorker 2
        let some (.done 14 v) := done.tasks.read 2 | bad "service return"
        unless v == Full.unit do bad "return value"
      else
        let .fault .limit := m.dispatch w | bad "service deadline"

def main (args : List String) : IO Unit := do
  let [file] := args | bad "expected reviewed Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "input"
  let some (s,h,_,_,_) := Mutex.Accept.inspect p | bad "launch"
  let some f := p.fns[10]? | bad "function"
  let [(site,answer)] := route p f (s.success grant) h | bad "issued log"
  unless site.call.op == .accept && answer.status == 1 do bad "changed observation"
  for tail in [55,77] do routed p site tail
  for socket in [2,-1] do
    let r ← published p (stream socket 99)
    retained r 1 site socket
    let sys := Race.system p (worker 0) grant
    if (Tasks.Selection.select sys r 1 {}).isSome then bad "accepted changed socket"
  IO.println "Echo streams checked 2 unread suffixes, 8 worker entries, 4 declined spawns and 2 changed accept replies."
