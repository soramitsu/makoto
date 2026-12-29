import HostCellEntryPublication

/-! Replace the unread stream. Check each allocation choice, the
    exact terminal step and the reply left at the front of the stream. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor Entry.Transcript
open HostReserve.VC.Package.Echo.Parent (emptyObs inputsAt)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo input " ++ msg))

private def performSetup (p : Schema.Program) (replies : Machine.Tape emptyObs)
    (site : HostLive.Site) (status : Int) (o : Heap.Oracle) : IO Unit := do
  let a := input o replies
  let some f := p.fns[10]? | bad "entry"
  let some c := Raw.beginAt Raw.machine p 10 | bad "control"
  let some t := Calls.prepare p f [] | bad "store"
  let .rejected .limit .. := HostReserve.enter p (Entry.refuel a 31) | bad "premature publication"
  let mut phase := Entry.origin a f c t
  for _ in [:32] do
    let .core (n+1) z u := phase | bad "short startup"
    phase := Entry.liftHop a n (Entry.one p f a z u)
  let .jobs (.running r) := phase | bad "delayed handoff"
  let service := Mutex.Accept.Race.system p replies o
  let setup := Echo.run p o {service with dispatch := fun _ => .fault .invalid}
  let mut pool := r
  for n in [:6] do
    let some (.live 10 q) := pool.tasks.read 1 | bad "caller"
    unless pool.tasks.next == 2 && (q.data.host.tape 0 site).val.status == status do
      bad "changed stream or early launch"
    if !o 0 && n == 2 || o 0 && !o 1 && n == 5 then
      let .ret v := setup.dispatch q | bad "no return"
      unless v == number 2 .U8 do bad "denial result"
      let some done := Mutex.Lifetime.Retire.finish p id pool | bad "retirement"
      unless done.after.refs.isEmpty && done.after.cells.isEmpty &&
          done.after.data.store.retired == (if o 0 then [1] else []) do bad "unreleased handle"
      return
    let some next := Tasks.Selection.select setup pool 1 {} | bad "stalled"
    pool := next
  let some (.live 10 q) := pool.tasks.read 1 | bad "publication"
  unless o 0 && o 1 && pool.tasks.next == 2 && pool.cells.next == 3 &&
      q.data.next == 2 && (q.data.host.tape 0 site).val.status == status do bad "post state"

def main (args : List String) : IO Unit := do
  let [file] := args | bad "reviewed Core"
  let some (p,_,x) := inspected (← IO.FS.readBinFile file).data.toList | bad "program"
  let [_,_,(site,_)] := x.log | bad "requests"
  for status in [-4095,-1,77,88] do
    let rs : Machine.Tape emptyObs := fun n query =>
      if n < 3 then inputsAt 1 n query else inputsAt status n query
    unless (unused rs x.log 0 site).val.status == status do bad "unadmitted suffix"
    for k in [:4] do
      performSetup p rs site status (fun i => if i == 0 then k % 2 == 1 else decide (k ≥ 2))
  IO.println "Echo setup checked 16 suffix changes, 12 terminal denials, 4 publications and 16 earlier cutoffs."
