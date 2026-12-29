import HostCellDispatch

/-! Run the caller's reply conversion and the granted child's first call in
    either order. No extra ticks are available in this dispatcher. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Post
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {s : Chain} {o : Heap.Oracle} {header launch z child : Start}
  {f : Func} {out : Goal.Out} {r : Table} {stop final : Config} {j : Task}

theorem site55 (h : Path p j z.ctrl stop final) :
    here z.ctrl.live.stack = some 55 := by
  have start := h.first
  cases j <;> simp only [before,Option.isSome_none,Option.isSome_some,if_true] at start
  all_goals cases start with | step first _ _ _ => exact first

theorem noCounter (h : here z.ctrl.live.stack = some 55) :
    atomic p root.budget z 3 = none := by
  have no : advance p root.budget z (.zero 18 13 23) = none := by
    cases eq : advance p root.budget z (.zero 18 13 23) with
    | none => rfl
    | some _ =>
      obtain ⟨_,_,⟨w,k,stmt,next,stack,fetch,code⟩,_⟩ := stepped eq
      rw [stack] at h
      simp only [here,fetch] at h
      unfold EchoShared.instruction at code
      split at code <;> simp at code
      · obtain ⟨rfl,rfl,rfl⟩ := code
        change (none : Option Nat) = some 55 at h
        contradiction
      · simp [Option.bind_eq_some_iff] at code
  simp [atomic,no]

theorem FromSpawn.dispatch {yes : Bool} (h : FromSpawn p o s r z (selected yes) stop final)
    (parentId : z.ctrl.live.fid = 10) (valid : parentData z.data = true) :
    (combined p o (rest p (locateAt p o))).dispatch (back z (selected yes)) =
      .next (suspended z (selected yes) stop) := by
  let q := back z (selected yes)
  have slots : q.aux = (issuedTo (selected yes)).slots :=
    congrArg HostSpawn.Snapshot.slots h.reply
  have counter : counterAct p root.budget o q 3 = none := by
    unfold counterAct
    rw [slots]
    exact noCounter (site55 h.path)
  have parent : q.ctrl.live.fid = 10 := parentId
  have read : convert p q = some (suspended z (selected yes) stop) := by
    have mu : q.aux 12 = some (.shared (.mutex 1)) := by rw [slots]; rfl
    have atom : q.aux 17 = some (.shared (.atomic 2)) := by rw [slots]; rfl
    have free : parentClear q.aux = true := by rw [slots]; rfl
    have ordinary : parentData q.data = true := valid
    simp only [convert,mu,atom,parent,free,ordinary,Bool.and_true]
    cases yes <;> exact h.prefixRun
  change (combined p o (rest p (locateAt p o))).dispatch q = _
  simp only [combined,slots,counter]
  change rest p (locateAt p o) q = _
  have cost : q.ctrl.ticks = 62 := h.started
  simp [rest,cost,parent,read]


/-- Distinct runnable threads write distinct table entries. -/
theorem resumeCommutes (a : Table) (q w : Start) :
    (a.resume 1 10 q).resume 2 14 w = (a.resume 2 14 w).resume 1 10 q := by
  unfold Tasks.Pool.resume Tasks.Table.put
  congr 2
  funext i
  by_cases eq : i = 1
  · subst i; rfl
  · simp [eq]

theorem parentTurn {yes : Bool} (h : Scheduled p o s header launch z child)
    (ok : validate p z (selected yes) = some (stop,final)) :
    let m := combined p o (rest p (locateAt p o))
    let r := resultPool (incoming s o launch) z child yes
    let t := suspended z (selected yes) stop
    Tasks.Reachable m (.running s.firstPool) (.running (r.resume 1 10 t)) ∧
    (r.resume 1 10 t).tasks.read 2 = (if yes then some (.live 14 child) else none) ∧
    (r.resume 1 10 t).cells = (s.finished o).cells ∧
    t.ctrl.ticks = 64 ∧
    (Raw.step Raw.machine p root.budget (advice (selected yes) (nextSite (selected yes)))
      t.ctrl).status = .abort .steps := by
  intro m r t
  obtain ⟨post,worker⟩ := fromSpawn h yes ok
  refine ⟨.step post.reached (.schedule post.active ?_),worker,post.cells,post.path.ticks,
    post.path.rejected⟩
  rw [post.dispatch h.callerId h.memory]
  exact .next

theorem bothOrders [Goal.Meaning] (h : Scheduled p o s header launch z child)
    (ok : validate p z (selected true) = some (stop,final))
    (check : EchoParent.Launch.inspect p = some (f,out))
    (verified : Goal.EchoStart.verify p = true) :
    let m := combined p o (rest p (locateAt p o))
    let r := resultPool (incoming s o launch) z child true
    let t := suspended z (selected true) stop
    ∃ g body sp w, Goal.EchoStart.Worker p g body sp ∧
      Child.Dispatch p g body z root.budget cells 1 0 child w ∧
      let a := r.resume 1 10 t
      let b := r.resume 2 14 w
      let u := a.resume 2 14 w
      Tasks.Reachable m (.running s.firstPool) (.running r) ∧
      Tasks.Step m (.running r) (.running a) ∧ Tasks.Step m (.running a) (.running u) ∧
      Tasks.Step m (.running r) (.running b) ∧ Tasks.Step m (.running b) (.running u) ∧
      u.tasks.read 1 = some (.live 10 t) ∧ u.tasks.read 2 = some (.live 14 w) ∧
      u.cells = (s.finished o).cells ∧ t.ctrl.ticks = 64 ∧ w.ctrl.ticks = 1 := by
  intro m r t
  obtain ⟨post,live⟩ := fromSpawn h true ok
  obtain ⟨g,body,sp,point⟩ := Goal.EchoStart.verified verified
  obtain ⟨_,w,made,entered,proof⟩ := Child.handoff (h.approach.links check).2.2
    point z root.budget (by decide) (by decide)
  cases Option.some.inj (made.symm.trans h.worker)
  refine ⟨g,body,sp,w,point,proof,?_⟩
  intro a b u
  have pause : m.dispatch (back z (selected true)) = .next t := post.dispatch h.callerId h.memory
  have start : m.dispatch child = .next w := dispatchChild proof entered h.childCursor
  have first : b.tasks.read 1 = some (.live 10 (back z (selected true))) := post.active
  have second : a.tasks.read 2 = some (.live 14 child) := live
  have granted : r.tasks.read 2 = some (.live 14 child) := live
  refine ⟨post.reached,.schedule post.active ?_,.schedule second ?_,.schedule granted ?_,
    ?_,rfl,rfl,post.cells,post.path.ticks,?_⟩
  · rw [pause]; exact .next
  · rw [start]; exact .next
  · rw [start]; exact .next
  · have eq : u = b.resume 1 10 t := resumeCommutes r t w
    rw [eq]
    refine .schedule first ?_
    rw [pause]; exact .next
  · obtain ⟨_,_,_,_,_,_,_,atWorker,_⟩ := proof.controls
    rw [atWorker]; rfl

#print axioms bothOrders
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Post
