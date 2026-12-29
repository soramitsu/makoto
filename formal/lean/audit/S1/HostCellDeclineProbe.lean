import HostCellDeclineBytes

/-! Reconstruct the raw tape independently of the proofs. Exercise the
    rejected task alongside controls for the frame, cell and threshold. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Mutex Accept
open HostReserve.VC.Package.Echo.Parent (grant root)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (why : String) : IO α :=
  throw (IO.userError ("Echo declined fork " ++ why))

private def advice (p : Schema.Program) (f : Schema.Func) (sites : List Nat) (q : Mutex.Start) :
    IO Fuel.Tape := do
  let mut path : Mutex.Start × Fuel.Tape := (q,[])
  for i in sites do
    let a := path.1
    let .ok d := effectAt machine (generic grant) p f a.data a.ctrl.live.stack | bad "reply"
    let some u := Decline.ordinary p f [i] a | bad "ordinary step"
    path := (u,path.2 ++ [d.advice])
  return path.2

private def replay (m : Mutex.Machine) (r : Table) (old new : Int) : IO Unit := do
  let some b := Tasks.Selection.select m r 1 {} | bad "increment"
  let some (.live 10 q) := b.tasks.read 1 | bad "lost parent"
  unless q.ctrl.ticks == 69 && Raw.Full.place machine q.ctrl.live.stack == 64 &&
      q.data.host.world.history.length == 5 &&
      (CellStep.store q).locals[42]? == some (EchoCounter.word old) &&
      Tasks.Selection.readCell b 2 .atomic 3 == some (EchoCounter.word new) do bad "atomic result"
  let some c := Tasks.Selection.select m b 1 {} | bad "rejoin"
  let some (.live 10 t) := c.tasks.read 1 | bad "no parent at loop"
  let some (.shared (.mutex 1)) := t.aux 12 | bad "mutex"
  let some (.shared (.atomic 2)) := t.aux 17 | bad "counter"
  let some (.record 3 []) := t.aux 38 | bad "lost error record"
  unless t.ctrl.ticks == 70 && Decline.top t && c.tasks.next == 2 && (c.tasks.read 2).isNone &&
      (CellStep.store t).locals[43]? == some (EchoCounter.word old) &&
      Tasks.Selection.readCell c 2 .atomic 3 == some (EchoCounter.word new) do bad "loop state"
  let .fault .limit := m.dispatch t | bad "terminal state"

def main (files : List String) : IO Unit := do
  let [file] := files | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,s,q,t) := Decline.check bs | bad "check"
  let some (_,header,_,z,_) := Accept.inspect p | bad "start"
  let some f := p.fns[10]? | bad "parent function"
  let some (_,endAt) := Post.validate p z none | bad "refusal"
  let parent := Post.continued z none endAt
  unless (Decline.reply parent).status == -1 &&
      (CellStep.store q).locals[40]? == some (number (-1) .I64) &&
      (CellStep.store q).locals[41]? == some (number (-1) .I64) do bad "close status"
  let node := Decline.resumed p q 0
  let first ← advice p f [61,62] parent
  let second ← advice p f [64,0,0,32] node
  let some (c,xs) := Fuel.tape p grant s header | bad "prefix"
  let tape := xs ++ Fuel.toLimit none ++ Fuel.suffix none ++ first ++ [{}] ++ second
  unless tape.length == 86 && q.ctrl.ticks == 68 && t.ctrl.ticks == 70 &&
      t.data.host.world.history.length == 5 do bad "length"
  for ticks in [:70] do
    let stopped := Raw.run machine p {root.budget with steps := ticks} c tape
    let .abort .steps := stopped.1 | bad s!"continued under limit {ticks}"
    unless stopped.2.ticks == ticks+1 do bad "incorrect charge"
  for ticks in [70,71,1024] do
    let (.running,u) := Raw.run machine p {root.budget with steps := ticks} c tape | bad "replay"
    unless Decline.top {t with ctrl := u} && u.ticks == 70 do bad "wrong loop boundary"
  for i in [12,17,38] do
    let calls := HostLive.Machine.put parent.data.host.calls
      (EchoCounter.put (CellStep.store parent) i (number 1 .U64))
    let edit := {parent with data := {parent.data with host := {parent.data.host with calls}}}
    if (Decline.prepare p f edit).isSome then bad "overlapping reference"
  for i in [:2] do
    if (Decline.ordinary p f ([61,62].set i 99) parent).isSome then bad "wrong close path"
  for i in [:4] do
    if (Decline.ordinary p f ([64,0,0,32].set i 99) node).isSome then bad "wrong return path"
  let m := Decline.host p grant
  let mut pool := s.firstPool
  for i in [:9] do
    let some u := Tasks.Selection.select m pool 1 {grant := i != 7} | bad s!"lost parent {i}"
    pool := u
  unless pool.tasks.next == 2 && (pool.tasks.read 2).isNone &&
      Tasks.Selection.readCell pool 2 .atomic 3 == some (EchoCounter.word 0) do bad "new task"
  replay m pool 0 1
  replay m (pool.replaceCell 2 (some ⟨.atomic,3,EchoCounter.word 18446744073709551615⟩))
    18446744073709551615 0
  for cell in [none,some ⟨.atomic,4,EchoCounter.word 0⟩,some ⟨.mutex,3,EchoCounter.word 0⟩] do
    if (Tasks.Selection.select m (pool.replaceCell 2 cell) 1 {}).isSome then bad "wrong cell"
  IO.println "Echo declined fork recorded NetClose(1) = -1 at site 61 and incremented cell 2 at site 63."
  IO.println "Echo declined fork rejoined loop 32 after 86 transitions, 70 ticks and 5 host events."
  IO.println "Echo declined fork checked U64 wrap and rejected 70 short budgets, 6 site edits, 3 overlaps and 3 invalid cells."
