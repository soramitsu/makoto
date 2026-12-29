import HostCellFiniteRetire

/-! Schedule all three worker turns, then poll. Project the two
    parent releases without scheduling an additional task transition. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Mutex Accept
open Mutex.Accept.Finite
open Mutex.Lifetime.Retire (erase)
set_option autoImplicit false
set_option maxRecDepth 8192

private def failTest {α : Type} (why : String) : IO α :=
  throw (IO.userError ("finite retirement " ++ why))

private def select (m : Mutex.Machine) (r : Mutex.Table) (i : Nat) : IO Mutex.Table := do
  let some t := Tasks.Selection.select m r i {grant := true} | failTest s!"task {i}"
  return t

private def trial (r : Mutex.Table) (name : Nat → Nat) : IO Unit := do
  let some cells := Retire.project name r | failTest "post-poll projection"
  let base := Owners.baseTable name
  let some a := SharedHeap.drop base 17 | failTest "drop 17"
  let some b := SharedHeap.drop a 12 | failTest "drop 12"
  unless base.refs == [name 1,name 2] && a.refs == [name 1] && b.refs.isEmpty &&
      a.data.store.retired == [name 2] && b.data.store.retired == [name 1,name 2] &&
      b.cells.isEmpty && base.data.next == b.data.next && cells.next == 3 do
    failTest "reference accounting"
  if (erase name base r.cells 2).isSome || (erase name base r.cells 1).isSome ||
      (erase name a r.cells 1).isSome then failTest "live reference lost"
  let some mid := erase name a r.cells 2 | failTest "counter release"
  unless (mid.read 1).isSome && (mid.read 2).isNone && (erase name b mid 1).isSome do
    failTest "mutex survived incorrectly"
  for i in [:4] do
    if (cells.read i).isSome || (erase name b cells i).isSome then failTest "double release"

private def controls (r : Mutex.Table) : IO Unit := do
  let some (.live 10 q) := r.tasks.read 1 | failTest "parent missing"
  let mutations := [
    r.resume 1 10 {q with aux := setSlot q.aux 12 none},
    r.resume 1 10 {q with aux := setSlot q.aux 17 none},
    r.resume 1 10 {q with aux := setSlot q.aux 47 (q.aux 17)},
    r.resume 1 10 {q with aux := setSlot q.aux 17 (q.aux 12)},
    {r with tasks := r.tasks.put 2 (some (.done 14 (EchoCounter.word 1)))},
    {r with tasks := r.tasks.put 2 (some (.done 7 Raw.Full.unit))},
    {r with tasks := r.tasks.put 2 none},
    {r with tasks := r.tasks.push (.live 14 q)},
    r.replaceCell 1 (some ⟨.mutex,2,EchoLock.stats 1 0⟩),
    r.replaceCell 2 (some ⟨.atomic,3,EchoCounter.word 0⟩),
    r.replaceCell 2 (some ⟨.atomic,2,EchoCounter.word 1⟩),
    r.replaceCell 2 none]
  for bad in mutations do
    if (Retire.project id bad).isSome then failTest "mutated ownership projection"
  if (Retire.project (fun _ => 1) r).isSome then failTest "aliased names"
  IO.println s!"Echo finite retirement rejected {mutations.length} edits and duplicate wrapper names."

def main (args : List String) : IO Unit := do
  let [path] := args | failTest "expected Echo Core"
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some (p,f,s,_,_,_) := Detach.check bytes | failTest "parent"
  unless (Finite.serviceCheck bytes).isSome do failTest "worker"
  let m := Finite.full p f
  let mut r := s.firstPool
  for _ in [:7] do r ← select m r 1
  for _ in [:3] do
    let pending ← select m r 1
    if (Retire.project id pending).isSome then failTest "worker still live"
    r ← select m r 2
  if (Retire.project id r).isSome then failTest "unconsumed grant"
  let v ← select m r 1
  for name in [id,fun i => 8-i,fun i => 2^63+i] do trial v name
  IO.println "Echo finite retirement cleared cells 2 and 1 after the poll for 3 sets of wrapper names."
  controls v
