import HostCellRelayEcho
import HostEchoFailure
import EchoModel

/-! Exercise the selected worker and the call transition only. The host
    context below is an input, with no external requests performed. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep
open HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def contextNode (p : Schema.Program) : Option (Node emptyObs) := do
  let f ← p.fns[10]?
  let ctrl ← Raw.beginAt Raw.machine p 10
  let args ← Calls.prepare p f []
  return ⟨ctrl,{HostBox.start request f args with next := 2},fun _ => none⟩

private def budget : Raw.Budget := ⟨1,2⟩

private def test (p : Schema.Program) (q : Node emptyObs) (x y : Int) : IO (Node emptyObs) := do
  let c := Worker.Joint.Single.cells
  let some child := Child.spawn p budget q c x y | bad "missing child"
  let some worker := Child.enter p budget child | bad "missing worker"
  let some (.shared (.mutex mu)) := worker.aux 1 | bad "missing mutex"
  let some (.shared (.atomic atId)) := worker.aux 2 | bad "missing counter"
  let [up] := worker.data.host.calls.saved | bad "caller slot"
  let [frame] := worker.ctrl.saved | bad "caller cursor"
  let [.block win] := frame.stack | bad "caller stack"
  unless mu == c.mutexId && atId == c.counterId && worker.ctrl.ticks == 1 &&
      worker.ctrl.live.fid == 7 && worker.data.next == 2 && worker.data.host.calls.room == 0 &&
      worker.data.host.calls.live.fid == 7 && up.fid == 14 && frame.fid == 14 && win.pc == 1 &&
      up.store.locals == (Child.scalars x y).locals &&
      (store worker).locals == (EchoStart.entry x y).locals do bad "incorrect worker projection"
  return child

private def occupy (q : Node emptyObs) (i : Nat) : Node emptyObs :=
  let s := store q
  let t := {s with locals := s.locals.set i (number 0 .U64)}
  {q with data := HostBox.commit q.data ⟨t,q.data.next,q.data.stock⟩}

private def relay (p : Schema.Program) (q : Node emptyObs) (src dst : Nat)
    (x y : Int) (b : Raw.Budget) (xs : List Closure.Slot) := do
  let some f := p.fns[10]? | none
  let c := Worker.Joint.Single.cells
  Relay.dispatch p f 4 (EchoParent.Launch.versions f) (EchoParent.Launch.input f)
    (c.cloned x y) 35 src EchoParent.captures dst xs b q

private def compare (p : Schema.Program) (q : Node emptyObs) (src dst : Nat) (x y : Int) :
    IO Unit := do
  let c := Worker.Joint.Single.cells
  let some (first,second) := relay p q src dst x y budget (Relay.echo c x y) | bad "relay"
  let [saved] := second.data.host.calls.saved | bad "relay caller"
  let some (.shared (.mutex mu)) := second.aux 1 | bad "relay mutex"
  let some (.shared (.atomic atId)) := second.aux 2 | bad "relay counter"
  unless first.ctrl.live.fid == src && second.ctrl.live.fid == dst && second.ctrl.ticks == 1 &&
      saved.fid == src && saved.store.locals == (Child.scalars x y).locals &&
      (store second).locals == (EchoStart.entry x y).locals && Calls.shape p second.data.host.calls &&
      mu == c.mutexId && atId == c.counterId do bad "relay output"

private def controls (p : Schema.Program) (q : Node emptyObs) : IO Unit := do
  let c := Worker.Joint.Single.cells
  let xs := Relay.echo c 17 1
  let some f := p.fns[14]? | bad "relay source"
  let some g := p.fns[7]? | bad "relay target"
  let some [⟨.Call none (.Fn 7) args [],0,a⟩,⟨.Return none,1,b⟩] := f.body | bad "relay body"
  let moved := {f with body := some (Relay.code 14 args a b)}
  let swapped := {p with fns := (p.fns.set 7 moved).set 14 g}
  for (x,y) in [(17,1),(0,0),(-(2^63),2^64-1),(2^63-1,0)] do
    compare p q 14 7 x y
    compare swapped q 7 14 x y
  for (x,y) in [(-(2^63)-1,0),(2^63,0),(17,-1),(17,2^64)] do
    if (relay p q 14 7 x y budget (Relay.echo c x y)).isSome then bad "relay range"
  for stale in [xs.dropLast,Relay.echo c 18 1,Relay.echo c 17 2,
      xs.set 1 (.cell {c.mu with tag := 9} (.Refined 9)),
      xs.set 2 (.cell {c.atom with tag := c.counterTag+1} (.Int .U64)),
      xs.set 2 (.cell {c.atom with id := c.mutexId} (.Int .U64)),
      xs.set 1 (.cell {c.mu with id := 0} (.Refined 2))] do
    if (relay p q 14 7 17 1 budget stale).isSome then bad "stale capture"
  for i in [1,2] do
    let edit := {f with body := some (Relay.code 7 (args.set i (.Value (.Copy i))) a b)}
    if (relay {p with fns := p.fns.set 14 edit} q 14 7 17 1 budget xs).isSome then
      bad "relay copied handle"
  for fuel in ([⟨0,2⟩,⟨1,1⟩] : List Raw.Budget) do
    if (relay p q 14 7 17 1 fuel xs).isSome then bad "relay exhaustion"
  let noDrops := {g with body := some [⟨.Return none,1,b⟩]}
  if (relay {p with fns := p.fns.set 7 noDrops} q 14 7 17 1 budget xs).isSome then
    bad "lost cleanup"

def main (paths : List String) : IO Unit := do
  let [file] := paths | bad "expected Echo core.json"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoModel.decode bs | bad "noncanonical Echo"
  let some q := contextNode p | bad "parent host context"
  let c := Worker.Joint.Single.cells
  unless EchoStart.verify p && (EchoParent.Launch.inspect p).isSome do bad "unchecked handoff"
  let child ← test p q 17 1
  for (x,y) in [(0,0),(-(2^63),2^64-1),(2^63-1,0)] do
    let _ ← test p q x y
  for (x,y) in [(-(2^63)-1,0),(2^63,0),(17,-1),(17,2^64)] do
    if (Child.spawn p budget q c x y).isSome then bad "out of range"
  for edit in [occupy child 1,occupy child 2,{child with aux := setSlot child.aux 1 none},
      {child with aux := setSlot child.aux 0 (child.aux 1)},
      {child with aux := setSlot child.aux 1 (child.aux 2)},
      {child with aux := setSlot child.aux 2 (some (.shared (.atomic c.mutexId)))},
      {child with aux := setSlot child.aux 2 (some (.shared (.atomic 0)))}] do
    if (Child.enter p budget edit).isSome then bad "malformed frame"
  for b in ([⟨0,2⟩,⟨1,1⟩] : List Raw.Budget) do
    if (Child.enter p b child).isSome then bad "exhausted call"
  let some f := p.fns[14]? | bad "no closure"
  let some [⟨.Call none (.Fn 7) args [],0,a⟩,⟨.Return none,1,b⟩] := f.body | bad "wrong call"
  for i in [1,2] do
    let code := EchoClosure.callBody (args.set i (.Value (.Copy i))) a b
    let edit := {p with fns := p.fns.set 14 {f with body := some code}}
    if (Child.spawn edit budget q c 17 1).isSome then bad "copied handle"
  IO.println "Echo relayed both handles from slot 14 to 7 on 4 scalar inputs."
  IO.println "Rejected 4 range violations, 7 invalid frames, 2 exhausted budgets and 2 handle copies."
  controls p q
  IO.println "Checked 4 spawn requests and 4 with exchanged caller and worker IDs. Rejected 16 relay edits."
