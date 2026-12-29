import HostCellRetire

/-! Both checked setup denials end with the entry task returning 2.
    The residual table is computed from the scheduler's last running
    pool and the shared-heap drops, without scheduling a cleanup action. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Lifetime.Retire
open Raw.Full SharedHeap
open SharedHeap.Schedule (Aligned)
open SharedHeap.Schedule.Lifetime (Drained)
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {s : Chain} {o : Heap.Oracle} {r : Table}
  {q dest : Start} {k : Tasks.Kind} {name : Nat → Nat}

/-- The retired book contains the external mutex name only if the
    earlier wrapper succeeded. Neither case leaves any resident cell. -/
structure Cleared (p : Schema.Program) (s : Chain) (o : Heap.Oracle) (name : Nat → Nat)
    (r : Table) (q dest : Start) (k : Tasks.Kind) (ids : List Nat) : Prop where
  terminal : Exit p o s r q dest k
  typed : Registry p r
  active : r.tasks.read 1 = some (.live 10 q)
  alone : ∀ i, i ≠ 1 → r.tasks.read i = none
  count : ∀ id, (owners name).count r.tasks id = ids.count id
  cleanup : ∃ x, finish p name r = some x ∧ inspect name q = some x.before ∧
    Aligned (owners name) x.before r.tasks ∧ x.before.refs = ids ∧
    Drained x.before x.after ids ∧ x.after.cells = [] ∧
    x.after.data.store.retired = ids ∧ x.after.books.Perm x.before.books ∧
    x.after.data.next = dest.data.next ∧ x.cells.next = r.cells.next ∧
    (∀ i, x.cells.read i = none) ∧
    (ids ≠ [] → erase name x.before r.cells 1 = none)

private theorem empty (valid : Registry p r) {c : Cells} (limit : c.next ≤ 3)
    (one : c.read 1 = none) (two : c.read 2 = none)
    (kept : ∀ property, r.cells.Valid property → c.Valid property) :
    ∀ i, c.read i = none := by
  intro i
  cases hit : c.read i with
  | none => rfl
  | some v =>
    obtain ⟨lo,hi⟩ := ((kept _ valid).2 i v hit).1
    have : i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl
    · exact hit.symm.trans one
    · exact hit.symm.trans two

theorem first (h : Ready p s) (no : o 0 = false) (name : Nat → Nat) :
    Cleared p s o name (s.first.pool o) (s.first.sent o) (s.declined o) .mutex [] := by
  obtain ⟨exit,size,missing,a,t,read,aligned,step,same,done,absent,_⟩ := declined h no name
  have good : Registry p (s.first.pool o) := (h.first.pair o (fun _ => .fault .invalid)).typed
  have time := (h.first.options o).2.2.2.1
  have exactTable : a = initialTable 1 [.pending 9 none] := by
    have eq := read
    unfold inspect at eq
    rw [(firstSlots h no).1,time] at eq
    exact Option.some.inj (eq.symm.trans rfl)
  have next : t.data.next = 1 := by rw [same,exactTable]; rfl
  have paid : t.data.store.retired = [] := by rw [same,exactTable]; rfl
  let r := s.first.pool o
  have active : r.tasks.read 1 = some (.live 10 (s.first.sent o)) := rfl
  have solo : ∀ i, i ≠ 1 → r.tasks.read i = none := by
    intro i ne
    simp [r,Ticket.pool,issued,fresh,initial,Tasks.Pool.resume,Tasks.Table.push,
      Tasks.Table.empty,Tasks.Table.put,ne]
  have last : erase name t r.cells 1 = some (r.cells.put 1 none) := by
    simp [erase,r,done.zero,exit.resident,size]
  obtain ⟨_,_,_,_,cursor,removed,others,valid⟩ := erased last
  have gone := empty good (Nat.le_trans (Nat.le_of_eq (cursor.trans size)) (by decide : 2 ≤ 3))
    removed ((others 2 (by decide)).trans missing) valid
  refine ⟨exit,good,active,solo,firstCounts h no name,⟨⟨a,t,r.cells.put 1 none⟩,?_,read,aligned,
    by rw [exactTable]; rfl,done,absent,paid,done.transfer.kept.2,next.trans time.symm,
    cursor,gone,fun ne => (ne rfl).elim⟩⟩
  have sz : r.tasks.next = 2 := rfl
  have blank : r.tasks.read 0 = none := solo _ (by decide)
  change finish p name r = _
  change r.cells.next = 2 at size
  have held : r.cells.read 1 = some ⟨.mutex,2,EchoLock.stats 0 0⟩ := exit.resident
  simp [finish,sz,blank,active,read,time,exit.returned,exit.aux,prior,held,size,step,absent,
    done.zero,next,paid,last,guard]

theorem second (h : Ready p s) (pass : o 0 = true) (no : o 1 = false) (name : Nat → Nat) :
    Cleared p s o name (s.post o) (s.sent o) (s.failed o) .atomic [name 1] := by
  obtain ⟨exit,size,atomic,a,u,t,z,read,aligned,discard,_,step,done,paid,absent,
    final,_,_,cursor⟩ := failed h pass no name
  have good : Registry p (s.post o) := (contents s o h).2.2.2.2.2
  have time := (h.atomic pass).2.2.2
  have endTime := (h.fail pass no).2.2.2.2
  have next : t.data.next = 2 := by
    rw [← cursor]
    unfold inspect at final
    rw [exit.aux,endTime] at final
    have eq : z = initialTable 2 [] := Option.some.inj (final.symm.trans rfl)
    rw [eq]; rfl
  have refs : a.refs = [name 1] := by
    rw [inspectedRefs read]
    simp only [owners,(secondSlots h pass no).1]
    rfl
  let r := s.post o
  have active : r.tasks.read 1 = some (.live 10 (s.sent o)) := rfl
  have solo : ∀ i, i ≠ 1 → r.tasks.read i = none := by
    intro i ne
    simp [r,Chain.post,Chain.resumed,counterPool,CellStep.created,Ticket.pool,issued,fresh,
      initial,Tasks.Pool.resume,Tasks.Table.push,Tasks.Table.empty,Tasks.Table.put,ne]
  have counter : erase name t r.cells 2 = some (r.cells.put 2 none) := by
    simp [erase,r,done.zero,atomic,size]
  obtain ⟨_,_,_,_,next2,removed2,other2,valid2⟩ := erased counter
  have held : r.cells.read 1 = some ⟨.mutex,2,EchoLock.stats 0 0⟩ := exit.resident
  have last : erase name t (r.cells.put 2 none) 1 = some ((r.cells.put 2 none).put 1 none) := by
    have sz : r.cells.next = 3 := size
    simp [erase,done.zero,next2,sz,other2 1 (by decide),held]
  obtain ⟨_,_,_,_,next1,removed1,other1,valid1⟩ := erased last
  have endSize := next1.trans next2
  have gone := empty good (Nat.le_of_eq (endSize.trans size)) removed1 ((other1 2 (by decide)).trans removed2)
    (fun property ok => valid1 property (valid2 property ok))
  refine ⟨exit,good,active,solo,secondCounts h pass no name,
    ⟨⟨a,t,(r.cells.put 2 none).put 1 none⟩,?_,read,aligned,refs,done,absent,paid,
      done.transfer.kept.2,next.trans endTime.symm,endSize,gone,?_⟩⟩
  · have sz : r.tasks.next = 2 := rfl
    have blank : r.tasks.read 0 = none := solo _ (by decide)
    change finish p name r = _
    change r.cells.next = 3 at size
    change r.cells.read 2 = _ at atomic
    simp [finish,sz,blank,active,read,time,exit.returned,exit.aux,prior,held,size,atomic,
      discard,step,counter,absent,done.zero,next,paid,last,guard]
  · intro _
    simp [erase,refs]

theorem checked (ok : Mutex.join p = some s) (o : Heap.Oracle)
    (stop : (o 0 && o 1) = false) (name : Nat → Nat) :
    Cleared p s o name (if o 0 then s.post o else s.first.pool o)
      (if o 0 then s.sent o else s.first.sent o) (s.lastNode o)
      (if o 0 then .atomic else .mutex) (if o 0 then [name 1] else []) := by
  have h := joined ok
  cases a : o 0 with
  | false =>
    simp only [Chain.lastNode,a,Bool.false_eq_true,if_false]
    exact first h a name
  | true =>
    simp only [a,Bool.true_and] at stop
    simp only [Chain.lastNode,a,stop,Bool.false_eq_true,if_true,if_false]
    exact second h a stop name

#print axioms first
#print axioms second
#print axioms checked
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Lifetime.Retire
