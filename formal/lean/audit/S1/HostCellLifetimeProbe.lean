import HostCellDrained

/-! Execute the reference projection on both failure branches. A cloned
    alias in the controls prevents last-reference retirement until the
    second owner is dropped. No task is scheduled by this projection. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Lifetime
open Raw.Full SharedHeap
set_option autoImplicit false
set_option maxHeartbeats 4000000

def cleanup (second : Bool) (a : SharedHeap.State) : Option SharedHeap.State := do
  if second then
    let u ← SharedHeap.drop a 14
    SharedHeap.drop u 12
  else SharedHeap.drop a 9

def pending (s : Chain) (o : Heap.Oracle) := if o 0 then s.sent o else s.first.sent o
def pool (s : Chain) (o : Heap.Oracle) := if o 0 then s.post o else s.first.pool o

theorem rollbackComplete {p : Schema.Program} {s : Chain} {o : Heap.Oracle}
    (h : Ready p s) (stop : (o 0 && o 1) = false) (name : Nat → Nat) :
    (s.lastNode o).aux = prior ∧
    ∃ a t, inspect name (pending s o) = some a ∧
      SharedHeap.Schedule.Aligned (owners name) a (pool s o).tasks ∧
      cleanup (o 0) a = some t ∧ t.refs = [] ∧ t.cells = [] ∧
      t.data.store.retired = (if o 0 then [name 1] else []) ∧
      t.books.Perm a.books ∧
      (∀ id, (owners name).count (pool s o).tasks id =
        (if o 0 then [name 1] else []).count id) := by
  refine ⟨(lastSlots h stop).1,?_⟩
  cases first : o 0 with
  | false =>
    obtain ⟨_,_,_,a,t,read,aligned,step,same,done,noneAt,_⟩ := declined h first name
    simp only [pending,pool,first,Bool.false_eq_true,ite_false]
    refine ⟨a,t,read,aligned,step,done.zero,noneAt,?_,done.transfer.kept.2,firstCounts h first name⟩
    rw [same]
    unfold inspect at read
    rw [(firstSlots h first).1,(h.first.options o).2.2.2.1] at read
    cases read
    rfl
  | true =>
    simp only [first,Bool.true_and] at stop
    obtain ⟨_,_,_,a,u,t,_,read,aligned,discard,_,step,done,retired,noneAt,_⟩ :=
      failed h first stop name
    simp only [pending,pool,first,if_true]
    exact ⟨a,t,read,aligned,by simp [cleanup,discard,step],done.zero,noneAt,
      retired,done.transfer.kept.2,secondCounts h first stop name⟩

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Lifetime

open Makoto.S1 Raw.Full HostLive.StaticFlow.CellStep
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)

private def trial (p : Schema.Program) (s : Mutex.Chain) (first second : Bool)
    (base : Nat) : IO Unit := do
  let o : Heap.Oracle := fun n => if n == 0 then first else second
  let name := fun i => base + i
  let r := Mutex.Lifetime.pool s o
  let q := Mutex.Lifetime.pending s o
  let some ⟨.mutex,2,v⟩ := r.cells.read 1 | failCase "lost resident mutex"
  unless v == EchoLock.stats 0 0 && r.cells.next == (if first then 3 else 2) do
    failCase "wrong registry"
  if first then
    let some ⟨.atomic,3,w⟩ := r.cells.read 2 | failCase "lost resident counter"
    unless w == EchoCounter.word 0 do failCase "wrong counter"
  else
    unless (r.cells.read 2).isNone do failCase "created counter on first denial"
  let m := Mutex.combined p o (fun _ => .fault .invalid)
  let .ret status := m.dispatch q | failCase "missing return"
  let some a := Mutex.Lifetime.inspect name q | failCase "missing ownership projection"
  let some t := Mutex.Lifetime.cleanup first a | failCase "missing cleanup"
  let some z := Mutex.Lifetime.inspect name (s.lastNode o) | failCase "wrong final slots"
  let before := if first then [name 1] else []
  unless status == number 2 .U8 && a.refs == before && t.refs.isEmpty && t.cells.isEmpty &&
      z.refs.isEmpty && z.cells.isEmpty && t.data.store.retired == before && a.books == t.books &&
      t.data.next == z.data.next do failCase "wrong wrapper retirement"
  let view := Mutex.Lifetime.owners name
  for i in [1,2,name 1,name 2] do
    unless view.count r.tasks i == before.count i do failCase "counted registry payload as owner"

/-- Both pending states and both cleared states must account for every
    spare slot. A direct or optional alias makes the projection invalid. -/
private def alteredFrames (s : Mutex.Chain) : IO Unit := do
  let first : Heap.Oracle := fun _ => false
  let second : Heap.Oracle := fun i => i == 0
  let pending := s.sent second
  let view := Mutex.Lifetime.owners id
  let mut edits := 0
  for q in [s.first.sent first,s.lastNode first,pending,s.lastNode second] do
    let baseline := (view.stack q).length
    for i in [:48] do
      if (q.aux i).isNone then
        for v in [Makoto.S1.Value.shared (.mutex 1),.optional (some (.shared (.atomic 2)))] do
          let t := {q with aux := setSlot q.aux i (some v)}
          unless (Mutex.Lifetime.inspect id t).isNone && (view.stack t).length == baseline + 1 do
            failCase s!"unaccounted reference at {i}"
          edits := edits + 1
    let changed := {q with data := {q.data with next := 3}}
    if (Mutex.Lifetime.inspect id changed).isSome then failCase "extra allocation"
  unless edits == 378 do failCase "incomplete cleanup coverage"
  for (q,cursor) in [(s.first.sent first,2),(pending,1)] do
    if (Mutex.Lifetime.inspect id {q with data := {q.data with next := cursor}}).isSome then
      failCase "wrong denial draw"
  for i in [0,2] do
    let t := {pending with aux := setSlot pending.aux 12 (some (.shared (.mutex i)))}
    if (Mutex.Lifetime.inspect id t).isSome then failCase "wrong resident mutex"

private def controls (s : Mutex.Chain) : IO Unit := do
  let o : Heap.Oracle := fun i => i == 0
  let name := fun i => 70 + i
  let some a := Mutex.Lifetime.inspect name (s.sent o) | failCase "missing second request"
  let some b := SharedHeap.drop a 14 | failCase "discard optional"
  let some c := SharedHeap.alias o b 12 17 | failCase "clone"
  let some d := SharedHeap.drop c 12 | failCase "release original"
  let some e := SharedHeap.drop d 17 | failCase "release alias"
  let checks := [
    (SharedHeap.drop b 14).isNone,
    (SharedHeap.drop d 12).isNone,
    (SharedHeap.drop e 17).isNone,
    (Mutex.Lifetime.cleanup false a).isNone,
    (Mutex.Lifetime.inspect name (s.success (fun _ => true))).isNone,
    c.refs.count 71 == 2 && c.data.store.retired.isEmpty,
    d.refs == [71] && d.data.store.retired.isEmpty,
    e.refs.isEmpty && e.data.store.retired == [71]]
  unless checks.length == 8 && checks.all id do failCase "bad last-owner control"

def main (args : List String) : IO Unit := do
  let [file] := args | failCase "expected echo.json"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | failCase "invalid Core"
  let some s := Mutex.join p | failCase "unexpected setup"
  for base in [40,103,421] do
    trial p s false false base
    trial p s false true base
    trial p s true false base
  controls s
  alteredFrames s
  IO.println "echo: 9 denied wrapper runs, 0 residual references, 8 controls"
  IO.println "Rejected 378 surplus references, 6 wrong cursors and 2 wrong mutex IDs."
