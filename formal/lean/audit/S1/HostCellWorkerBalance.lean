import HostCellWorkerRetains

/-! Apply the reference count invariant to the selected worker service.
    Include the pool at completion even when the parent's next turn
    will be its last. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Decision
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Choices Owners SharedHeap.Schedule
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 8192

variable {a u : Table} {name : Nat → Nat}
    {p : Schema.Program} {s : Chain} {o : Heap.Oracle} {k : Nat}
    {z w child launch : Start} {b : Goal.EchoStart.Body} {g : Func} {accept deny : Post.Config}

theorem Response.retains [Goal.Meaning] (result : Response p b w a u)
    (checked : Checked p s launch z child g deny accept)
    (one : o 0 = true) (two : o 1 = true)
    (d : Child.Dispatch p g b z root.budget cells 1 0 child w)
    {sp : Span} (worker : Goal.EchoStart.Worker p g b sp)
    (stage : Stage (incoming s o launch) z child w deny accept a k)
    (live : a.tasks.read 2 = some (.live 14 w))
    (no : (WorkerTurn.first w).status ≤ 0) (name : Nat → Nat) :
    Retains name (host p o) u := by
  have ready := result.ending checked one two d worker stage live no
  obtain ⟨header,input⟩ := checked.inspect
  obtain ⟨_,_,launchFn⟩ := checked.launchFn
  obtain ⟨_,yes⟩ := checked.granted
  have h := Accept.scheduled input launchFn one two
  have post := (Post.fromSpawn h true yes).1
  have move : (legacy p o).dispatch (back z (some 2)) = .next (held z true accept) :=
    post.dispatch h.callerId h.memory
  have go : (host p o).dispatch (back z (some 2)) = .next (held z true accept) := by
    simp [host,Choices.machine,move,Choices.route]
  have done : (host p o).dispatch (held z true accept) = .fault .limit :=
    cutoff (z := z) post.path
  have ne : child ≠ w := by
    intro eq
    have before : child.data.host.calls.live.fid = 14 := by rw [d.caller]
    rw [eq,d.service] at before
    contradiction
  have slots : a.tasks.next = 3 ∧
      (a.tasks.read 1 = some (.live 10 (back z (some 2))) ∨
       a.tasks.read 1 = some (.live 10 (held z true accept))) := by
    cases stage with
    | fork | refused | closed =>
      change none = some (.live 14 w : Tasks.Thread Start Raw.Full.Value) at live
      contradiction
    | granted | parentFirst =>
      change some (.live 14 child : Tasks.Thread Start Raw.Full.Value) = some (.live 14 w) at live
      cases live
      contradiction
    | childFirst => exact ⟨rfl,.inl rfl⟩
    | together => exact ⟨rfl,.inr rfl⟩
  have parent := result.parent
  rw [Response,if_neg (by omega)] at result
  obtain ⟨t,_,_,_,rfl⟩ := result
  refine ⟨ready,slots.1,?_,?_⟩
  · intro q read
    rw [parent] at read
    rcases slots.2 with waiting | paused
    · rw [waiting] at read
      cases read
      refine ⟨replyRefs h name true,fun _ e => ?_⟩
      rw [go] at e
      cases e
      exact pauseRefs name _ _ _
    · rw [paused] at read
      cases read
      exact ⟨pauseRefs name _ _ _,fun _ e => by rw [done] at e; contradiction⟩
  · intro v read
    let next := WorkerTurn.continuation w b t 35 (EchoCounter.word 0)
    change some (.live 14 next : Tasks.Thread Start Raw.Full.Value) = _ at read
    have eq : next = v := (Tasks.Thread.live.inj (Option.some.inj read)).2
    rw [← eq]
    exact serviceRefs d name

private theorem chain {m : Mutex.Machine} {x y z : Choices.State}
    (h : Tasks.Reachable m x y) (tail : Tasks.Reachable m y z) :
    Tasks.Reachable m x z := by
  induction tail with
  | refl => exact h
  | step _ act ih => exact .step ih act

/-- Both orders admit a real completion. Every running state after
    the counter update retains the invariant, including the state
    with a completed worker and the suspended parent. -/
theorem ownersFromBytes {bytes : List UInt8} (ok : inspect bytes = some (p,s))
    (one : o 0 = true) (two : o 1 = true) (different : name 1 ≠ name 2) (parentFirst : Bool) :
    ∃ a u t : Table, Tasks.Reachable (host p o) (.running s.firstPool) (.running a) ∧
      (∃ q, a.tasks.read 1 = some (.live 10 q) ∧ q.ctrl.ticks = if parentFirst then 64 else 62) ∧
      Chosen (host p o) a 2 (.running u) ∧ Aligned (Owners.view name) (forkedTable name) u.tasks ∧
      Chosen (host p o) u 2 (.running t) ∧
      Update (Owners.view name) (forkedTable name) u.tasks (baseTable name) t.tasks ∧
      (∀ r : Table, Tasks.Reachable (host p o) (.running u) (.running r) →
        Retains name (host p o) r) ∧
      t.tasks.read 2 = some (.done 14 Raw.Full.unit) ∧
      Aligned (Owners.view name) (baseTable name) t.tasks ∧
      ∀ out, ¬ Chosen (host p o) t 2 out := by
  letI : Goal.Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  obtain ⟨_,launch,z,child,g,deny,accept,checked,reply⟩ := inspectSound ok
  obtain ⟨_,input⟩ := checked.inspect
  obtain ⟨_,_,fn⟩ := checked.launchFn
  obtain ⟨_,no⟩ := checked.refused
  obtain ⟨_,yes⟩ := checked.granted
  obtain ⟨_,_,_,close⟩ := checked.close
  obtain ⟨prefixRun,f,b,sp,w,worker,d,rows⟩ :=
    exhaustive input fn one two no yes (WorkerTurn.handle p)
  have select : ∃ a k act, Stage (incoming s o launch) z child w deny accept a k ∧
      Row (host p o) a act (some (WorkerTurn.handle p w)) ∧
      a.tasks.read 2 = some (.live 14 w) ∧
      ∃ q, a.tasks.read 1 = some (.live 10 q) ∧ q.ctrl.ticks = if parentFirst then 64 else 62 := by
    have h := Accept.scheduled input fn one two
    cases parentFirst
    · refine ⟨_,_,_,.childFirst,rows.childFirst,rfl,back z (some 2),rfl,?_⟩
      exact (Post.fromSpawn h true yes).1.started
    · refine ⟨_,_,_,.together,rows.together,rfl,held z true accept,rfl,?_⟩
      exact (Post.fromSpawn h true yes).1.path.ticks
  obtain ⟨a,_,act,stage,row,live,ticks⟩ := select
  obtain ⟨reach,same⟩ := Choices.reachable rows stage
  have fresh : a.cells.read 2 = some ⟨.atomic,3,EchoCounter.word 0⟩ := by
    rw [same]
    exact WorkerTurn.resident s o
  obtain ⟨eq,u,response,unique⟩ := firstAction worker d checked.handoff close checked.accepted fresh o
  subst f
  have status : (WorkerTurn.first w).status ≤ 0 := by
    unfold WorkerTurn.first
    rw [d.stable.2.2.1]
    exact reply
  have keep := response.retains checked one two d worker stage live status name
  have read := (row.choices 2 (.running u)).mpr (.inr ⟨rfl,_,rfl,(unique _).mpr rfl⟩)
  have active : ∃ v, u.tasks.read 2 = some (.live 14 v) := by
    rw [Response,if_neg (by omega)] at response
    obtain ⟨t,_,_,_,rfl⟩ := response
    exact ⟨_,rfl⟩
  obtain ⟨v,found⟩ := active
  have fin : (host p o).dispatch v = .ret Raw.Full.unit := by
    rcases keep.ready.2.1 with done|⟨q,eq,ret⟩
    · rw [done] at found; cases found
    · rw [eq] at found; cases found; exact ret
  let t := {u with tasks := u.tasks.put 2 (some (.done 14 Raw.Full.unit))}
  have fire : Tasks.Fire (host p o) u 2 14 ((host p o).dispatch v) (.running t) := by
    rw [fin]
    exact .finish (by decide)
  rcases keep.aligned different with ⟨done,_⟩ | ⟨_,_,before,update⟩
  · rw [done] at found; cases found
  have done : t.tasks.read 2 = some (.done 14 Raw.Full.unit) := rfl
  refine ⟨a,u,t,chain prefixRun reach,ticks,read,before,⟨_,_,found,fire⟩,update,
    fun _ h => keep.later h,done,(preserve before update).1,?_⟩
  rintro _ ⟨_,_,eq,_⟩
  rw [done] at eq
  cases eq

#print axioms ownersFromBytes
#print axioms Response.retains
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Decision
