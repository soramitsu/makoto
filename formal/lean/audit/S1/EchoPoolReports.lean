import EchoPool

/-! Execute the reports on the same task and cell tables. The tag check,
    read of the old payload and under-lock call all occur at selection. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Joint
open Schema Raw Full Goal Capture Tasks Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

def inputs (x y : Nat) : List Event → Tape
  | [] => []
  | e::es => (e.task,Capture.answer e x y)::
      inputs (x + e.record.received.length) (y + e.record.acknowledged.length) es

def total (x y : Nat) (es : List Event) :=
  let rs := es.map Event.record
  tally (x + (rs.flatMap Record.received).length) (y + (rs.flatMap Record.acknowledged).length)

def write (r : Pool) (i : TaskId) (q : HostSpawn.Snapshot) (es : List Event)
    (cell : CellId) (value : EchoLock.V) :=
  (r.resume i 14 ⟨q,.reports es⟩).replaceCell cell (some ⟨.mutex,2,value⟩)

variable {ctx : Context} {r : Pool} {q : HostSpawn.Snapshot} {i x y : Nat}
    {es : List Event} {d : Turn.Code}

theorem publish (site : Turn.Site ctx.program d) (op : ctx.op = d.stmt)
    (depth : 2 ≤ ctx.budget.depth) (steps : 26 ≤ ctx.budget.steps) (time : 26 ≤ ctx.fuel)
    (good : Good owns r) (live : r.tasks.read i = some (.live 14 ⟨q,.reports es⟩))
    (found : r.cells.read ctx.cells.mutexId = some ⟨.mutex,2,tally x y⟩)
    (le : y ≤ x) (funds : Funded (x-y) (es.map Event.record))
    (seen : es.all (agrees ctx.program d.stmt ctx.cells.mutexId ctx.cells.counterId
      ctx.cells.counterTag i) = true) :
    ∃ u, Selection.Allowed (machine ctx) r (inputs x y es) ∧
      Selection.replay (machine ctx) r (inputs x y es) = some u ∧
      Good owns u ∧ u.tasks.read i = some (.live 14 ⟨q,.reports []⟩) ∧
      u.cells.read ctx.cells.mutexId = some ⟨.mutex,2,total x y es⟩ ∧
      u.tasks.next = r.tasks.next ∧
      (∀ k, k ≠ i → u.tasks.read k = r.tasks.read k) ∧
      (∀ k, k ≠ ctx.cells.mutexId → u.cells.read k = r.cells.read k) := by
  induction es generalizing r x y with
  | nil =>
    refine ⟨r,trivial,rfl,good,live,?_,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
    simpa [total] using found
  | cons e es ih =>
    simp only [List.all_cons,Bool.and_eq_true] at seen
    obtain ⟨same,captured⟩ := agreesIff.mp seen.1
    subst i
    obtain ⟨_,_,_,_,shape⟩ := EchoLock.Record.structural site.exit.recorder
    simp only [List.map_cons,Funded] at funds
    obtain ⟨⟨_,recv,sent,_⟩,bound,tail⟩ := funds
    let rx := x + e.record.received.length
    let tx := y + e.record.acknowledged.length
    let value := tally rx tx
    let cell := ctx.cells.mutexId
    let frame := EchoLockStep.worker cell ctx.cells.counterId ctx.cells.counterTag e.store
    let lock := EchoLock.call ctx.program ctx.budget ctx.fuel (report cell e.record) frame
    have ran := (EchoLock.Record.changes (q := report cell e.record) shape rfl rfl
      (clipped x) (clipped y) (small recv) (small sent) depth steps time).1
    rw [credit bound le] at ran
    have action : (machine ctx).dispatch ⟨q,.reports (e::es)⟩ =
        .withLock cell 2 ⟨lock.body,lock.requires,lock.ensures,fun _ => ⟨q,.reports es⟩⟩ := by
      change posting ctx q e es = _
      simp only [posting,op,captured]
      rfl
    let c := Capture.answer e x y
    let mid := write r e.task q es cell value
    have offer : Selection.Permitted (machine ctx) r e.task c := by
      intro tag node read
      rw [live] at read
      cases read
      rw [action]
      exact ⟨tally x y,fun _ => false,value,Full.unit,found,rfl,ran⟩
    have select : Selection.select (machine ctx) r e.task c = some mid := by
      simp only [Selection.select,live,action,Selection.next,cell,Selection.readCell_iff.mpr found]
      rfl
    have shared : Good owns mid := by
      have next := good.resume (dest := ⟨q,.reports es⟩) live (fun _ h => h)
      exact next.write (j := cell) found value
    have thread : mid.tasks.read e.task = some (.live 14 ⟨q,.reports es⟩) := by
      simp [mid,write,Tasks.Pool.replaceCell,Tasks.Pool.resume,Table.put]
    have updated : mid.cells.read ctx.cells.mutexId = some ⟨.mutex,2,value⟩ := by
      simp [mid,write,cell,Tasks.Pool.replaceCell,Table.put]
    have size : rx-tx = x-y+e.record.received.length-e.record.acknowledged.length := by
      unfold rx tx
      omega
    have enough : tx ≤ rx := by unfold rx tx; omega
    obtain ⟨u,ok,done,stable,finish,final,count,others,untouched⟩ :=
      ih shared thread updated enough (size.symm ▸ tail) seen.2
    obtain ⟨allowed,replay⟩ := Selection.prepend offer select ok done
    refine ⟨u,allowed,replay,stable,finish,?_,count,?_,?_⟩
    · simpa [total,← Nat.add_assoc,rx,tx] using final
    · intro k ne
      rw [others k ne]
      simp [mid,write,Tasks.Pool.replaceCell,Tasks.Pool.resume,Table.put,ne]
    · intro k ne
      rw [untouched k ne]
      simp [mid,write,Tasks.Pool.replaceCell,Tasks.Pool.resume,Table.put,cell,ne]

#print axioms publish
end Makoto.S1.HostLive.StaticFlow.Worker.Joint
