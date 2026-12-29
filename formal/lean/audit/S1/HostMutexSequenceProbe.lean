import HostCellSetup
import EchoModel

/-! No host I/O. Use the same admitted error replies for the environment
    lookups, a successful listener status and both choices of each
    allocation. Check the old ordinary-machine refusal independently. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep
open HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def pick (m : Mutex.Machine) (r : Mutex.Table) : IO (Mutex.Table × Mutex.Start) := do
  let some after := Tasks.Selection.select m r 1 {} | bad "scheduler selection"
  let some (.live 10 q) := after.tasks.read 1 | bad "lost parent"
  return (after,q)

private def denial (m : Mutex.Machine) (q : Mutex.Start) : IO Unit := do
  let .ret v := m.dispatch q | bad "denial did not return"
  unless v == number 2 .U8 do bad "wrong denial status"

private def trial (p : Schema.Program) (s : Mutex.Chain) (a b : Bool) : IO Unit := do
  let o : Heap.Oracle := fun i => if i = 0 then a else b
  let .rejected .invalid 12 29 := HostReserve.enter p {HostReserve.VC.Package.Echo.Parent.request with oracle := o}
    | bad "lost ordinary refusal"
  let m := Mutex.combined p o (fun _ => .fault .invalid)
  let (r,q) ← pick m s.firstPool
  let some ⟨.mutex,2,value⟩ := r.cells.read 1 | bad "missing mutex"
  let some (.mutex 1) := q.aux 8 | bad "raw mutex handle"
  unless value == EchoLock.stats 0 0 && q.ctrl.ticks == 29 &&
      (store q).locals[7]? == some Full.empty && q.data.next == 0 do bad "mutex payload"
  let (r,q) ← pick m r
  unless q.data.next == 1 && q.ctrl.ticks == 30 && (q.aux 8).isNone do bad "mutex cursor"
  if !a then
    let some (.optional none) := q.aux 9 | bad "mutex rejection"
    unless r.cells.next == 2 do bad "unexpected atomic"
    return ← denial m q
  let (r,q) ← pick m r
  let some (.shared (.mutex 1)) := q.aux 12 | bad "mutex transfer"
  unless q.ctrl.ticks == 33 && (q.aux 9).isNone do bad "mutex branch"
  let (r,q) ← pick m r
  let some ⟨.atomic,3,z⟩ := r.cells.read 2 | bad "missing atomic"
  let some (.atomic 2) := q.aux 13 | bad "raw atomic handle"
  unless z == number 0 .U64 && q.data.next == 1 && q.ctrl.ticks == 34 do bad "atomic payload"
  let (r,q) ← pick m r
  unless q.data.next == 2 && q.ctrl.ticks == 35 && (q.aux 13).isNone do bad "atomic cursor"
  if !b then
    let some (.optional none) := q.aux 14 | bad "atomic rejection"
    let some (out,some _) := unwrap p root.budget q .atomic | bad "cleanup"
    unless (out.aux 12).isNone && (out.aux 14).isNone && out.ctrl.ticks == 38 do bad "leaked handle"
    return ← denial m q
  let (r,q) ← pick m r
  let some (.shared (.mutex 1)) := q.aux 12 | bad "lost mutex"
  let some (.shared (.atomic 2)) := q.aux 17 | bad "lost count"
  unless q.data.next == 2 && r.cells.next == 3 && q.ctrl.ticks == 38 &&
      q.data.host.world.history.length == 3 && (q.aux 14).isNone do bad "completed setup"

private def change (q : Mutex.Start) (i : Nat) (v : Full.Value) : Mutex.Start :=
  let s := store q
  let t := {s with locals := s.locals.set i v}
  {q with data := HostBox.commit q.data ⟨t,q.data.next,q.data.stock⟩}

private def edits (p : Schema.Program) (s : Mutex.Chain) : IO Unit := do
  let q := s.first.before
  let some g := p.fns[24]? | bad "missing constructor"
  for edit in [{g with intrinsic := none},{g with intrinsic := some (.Sync .AtomicNew)},
      {g with ret := .Int .U64},{g with params := []}] do
    if (Mutex.make {p with fns := p.fns.set 24 edit} root.budget q).isSome then bad "wrong declaration"
  for edit in [change q 7 Full.empty,change q 7 (number 3 .U8),
      change q 7 (EchoLock.stats 0 1),change q 8 (number 0 .U64),
      {q with aux := setSlot q.aux 7 (some (.atomic 6))},
      {q with aux := setSlot q.aux 8 (some (.mutex 1))}] do
    if (Mutex.make p root.budget edit).isSome then bad "bad constructor operands"
  if (Mutex.make p ⟨28,3⟩ q).isSome then bad "spent constructor"
  let later := Mutex.created s.first.change 1
  for edit in [change later 8 (number 1 .U8),change later 9 (number 1 .U64),
      {later with aux := setSlot later.aux 8 none},
      {later with aux := setSlot later.aux 8 (some (.mutex 0))},
      {later with aux := setSlot later.aux 8 (some (.atomic 1))},
      {later with aux := setSlot later.aux 9 (some (.optional none))}] do
    if (Mutex.wrap p root.budget grant edit).isSome then bad "bad wrapper operands"
  if (Mutex.wrap p ⟨29,3⟩ grant later).isSome then bad "spent wrapper"

def main (paths : List String) : IO Unit := do
  let [file] := paths | bad "expected echo/core.json"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,s) := Mutex.inspect bs | bad "setup check failed"
  for a in [false,true] do
    for b in [false,true] do trial p s a b
  edits p s
  IO.println "Echo preserved the site 12 refusal for 4 oracles and scheduled setup through site 24 or denial."
  IO.println "Rejected 4 constructor declaration edits, 12 invalid or occupied operands and 2 exhausted budgets."
