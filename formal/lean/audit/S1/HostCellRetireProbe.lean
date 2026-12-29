import HostCellRetireExit

/-! Run the actual scheduler up to the return, then measure its registry
    and the residual projection separately. No additional turn is issued. -/
open Makoto.S1 Raw.Full HostLive.StaticFlow.CellStep Mutex
open Mutex.Lifetime.Retire
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (why : String) : IO α := throw (IO.userError ("Echo cleanup " ++ why))

private def runToChoice (p : Schema.Program) (s : Chain) (o : Heap.Oracle) : IO Table := do
  let m := combined p o (fun _ => .fault .invalid)
  let mut r := s.firstPool
  let turns := if o 0 then 5 else 2
  for _ in [:turns] do
    let some next := Tasks.Selection.select m r 1 {} | bad "missing setup turn"
    r := next
  return r

private def trial (p : Schema.Program) (s : Chain) (first second : Bool) (base : Nat) :
    IO Table := do
  let o : Heap.Oracle := fun n => if n == 0 then first else second
  let name := fun i => base+i
  let r ← runToChoice p s o
  let some (.live 10 q) := r.tasks.read 1 | bad "entry absent"
  let m := combined p o (fun _ => .fault .invalid)
  let .ret status := m.dispatch q | bad "did not exit"
  unless status == number 2 .U8 && (Tasks.Selection.select m r 1 {}).isNone do
    bad "wrong return"
  let some x := finish p name r | bad "missing retirement"
  let ids := if first then [name 1] else []
  let next := if first then 3 else 2
  unless r.cells.next == next && x.cells.next == next && x.before.refs == ids &&
      x.after.data.next == next - 1 && x.after.data.next == x.before.data.next &&
      x.after.data.store.retired == ids && x.after.books == x.before.books &&
      x.after.cells.isEmpty && x.after.refs.isEmpty do bad "wrong owner book"
  for i in [:next+1] do
    unless (x.cells.read i).isNone && (erase name x.after x.cells i).isNone do
      bad "cell survived or was erased twice"
  for i in [1:next] do
    unless (r.cells.read i).isSome do bad "lost the original registry"
  let sentinel : Tasks.Cell Raw.Full.Value := ⟨.atomic,3,EchoCounter.word 7⟩
  let fresh := x.cells.push sentinel
  let some ⟨.atomic,3,value⟩ := fresh.read next | bad "fresh key missing"
  unless fresh.next == next+1 && value == EchoCounter.word 7 &&
      (fresh.read 1).isNone && (!first || (fresh.read 2).isNone) do bad "recycled key"
  return r

private def malformed (p : Schema.Program) (r : Table) (second : Bool) : IO Nat := do
  let some (.live 10 q) := r.tasks.read 1 | bad "missing parent"
  let extra := {q with aux := setSlot q.aux 31 (some (.shared (.mutex 1)))}
  let edits := [
    {r with tasks := r.tasks.put 1 none},
    {r with tasks := r.tasks.push (.live 14 q)},
    {r with tasks := r.tasks.put 0 (some (.live 10 q))},
    r.resume 1 11 q, r.resume 1 10 extra,
    r.resume 1 10 {q with data := {q.data with next := 3}},
    {r with cells := {r.cells with next := r.cells.next+1}},
    r.replaceCell 1 none,
    r.replaceCell 1 (some ⟨.atomic,2,EchoLock.stats 0 0⟩),
    r.replaceCell 1 (some ⟨.mutex,3,EchoLock.stats 0 0⟩),
    r.replaceCell 1 (some ⟨.mutex,2,EchoLock.stats 1 0⟩)] ++
    if second then [
      r.replaceCell 2 none,
      r.replaceCell 2 (some ⟨.mutex,3,EchoCounter.word 0⟩),
      r.replaceCell 2 (some ⟨.atomic,2,EchoCounter.word 0⟩),
      r.replaceCell 2 (some ⟨.atomic,3,EchoCounter.word 1⟩)] else []
  for edit in edits do
    if (finish p id edit).isSome then bad "accepted altered task or cell"
  return edits.length

private def aliases (p : Schema.Program) (r : Table) : IO Unit := do
  let name := fun i => i+40
  let some x := finish p name r | bad "missing second denial"
  let some b := SharedHeap.drop x.before 14 | bad "missing empty optional"
  let some c := SharedHeap.alias (fun _ => false) b 12 17 | bad "copy"
  let some d := SharedHeap.drop c 12 | bad "first release"
  let some e := SharedHeap.drop d 17 | bad "last release"
  for t in [b,c,d] do
    unless (erase name t r.cells 1).isNone && t.data.store.retired.isEmpty do
      bad "removed a referenced mutex"
  let some left := erase name e r.cells 1 | bad "last alias did not enable erasure"
  let some ⟨.atomic,3,value⟩ := left.read 2 | bad "lost unrelated counter"
  unless c.refs.count 41 == 2 && d.refs == [41] && e.refs.isEmpty &&
      e.data.store.retired == [41] && e.data.next == 2 && (left.read 1).isNone &&
      value == EchoCounter.word 0 && left.next == 3 do bad "wrong release order"

def main (files : List String) : IO Unit := do
  let [file] := files | bad "expected echo.json"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "invalid Core"
  let some s := Mutex.join p | bad "invalid setup"
  let mut edits := 0
  for base in [0,73,451] do
    let r ← trial p s false false base
    let _ ← trial p s false true base
    let t ← trial p s true false base
    if base == 0 then
      let before ← malformed p r false
      let after ← malformed p t true
      edits := before + after
      aliases p t
  let successful ← runToChoice p s (fun _ => true)
  unless (finish p id successful).isNone && edits == 26 do bad "unexpected success or controls"
  IO.println "Echo retirement checked 9 exits, 0 resident cells after cleanup, fresh keys 2 and 3."
  IO.println s!"Rejected {edits} task or registry edits, 3 live releases and the granted path."
