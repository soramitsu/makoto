import HostCellTurns
import HostCellAliases

/-! Count the live mutex and counter at the first spawn. The parent holds
    slots 12 and 17. Both closure and worker hold 1 and 2. The argument
    moves go through temporary slots inside the indivisible spawn turn.
    Count every position in the frame window, even where no handle is
    expected on the reached path. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Owners
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

abbrev view := Mutex.Lifetime.owners

variable {p : Schema.Program} {s : Chain} {o : Heap.Oracle} {header launch z child w : Start}
  {a : Table} {stop final : Post.Config}

def pair (name : Nat → Nat) := [name 1,name 2]

theorem launchRefs (h : Scheduled p o s header launch z child) (name : Nat → Nat) :
    (view name).stack launch = pair name := by
  simp only [view,Mutex.Lifetime.owners,h.approach.frame]
  rfl

theorem replyRefs (h : Scheduled p o s header launch z child) (name : Nat → Nat) (yes : Bool) :
    (view name).stack (back z (Post.selected yes)) = pair name := by
  obtain ⟨_,_,_,_,_,_,_,answer,held⟩ := h.selected yes
  have slots : (back z (Post.selected yes)).aux =
      setSlot fixed 35 (some (HostSpawn.answer (Post.selected yes))) := by
    funext i
    by_cases eq : i = 35
    · subst i; exact answer
    · exact (held i eq).trans (slot_frame fixed (some (HostSpawn.answer (Post.selected yes))) eq).symm
  simp only [view,Mutex.Lifetime.owners,slots]
  cases yes <;> rfl

theorem childRefs (h : Scheduled p o s header launch z child) (name : Nat → Nat) :
    (view name).stack child = pair name := by
  have ok := h.worker
  simp only [Child.spawn,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,_,_,eq⟩ := ok
  rw [← eq]
  rfl

theorem pauseRefs (name : Nat → Nat) (z : Start) (j : Post.Task) (stop : Post.Config) :
    (view name).stack (Post.suspended z j stop) = pair name := by
  cases j <;> rfl

theorem serviceRefs {g : Func} {body : Goal.EchoStart.Body}
    (d : Child.Dispatch p g body z root.budget cells 1 0 child w) (name : Nat → Nat) :
    (view name).stack w = pair name := by
  simp only [view,Mutex.Lifetime.owners,d.held.2]
  rfl

theorem incomingCount (h : Scheduled p o s header launch z child) (name : Nat → Nat) (id : Nat) :
    (view name).count (incoming s o launch).tasks id = (pair name).count id := by
  let r := incoming s o launch
  have size : r.tasks.next = 2 := rfl
  have zero : r.tasks.read 0 = none := rfl
  have active : r.tasks.read 1 = some (.live 10 launch) := rfl
  change (view name).count r.tasks id = _
  unfold View.count
  rw [size]
  change 0 + ((view name).ids (r.tasks.read 0)).count id +
    ((view name).ids (r.tasks.read 1)).count id = _
  rw [zero,active]
  change 0 + ((view name).stack launch).count id = _
  rw [launchRefs h,Nat.zero_add]

def result (name : Nat → Nat) (yes : Bool) : SharedHeap.State :=
  if yes then forkedTable name else declinedTable name

theorem selectedOwners (h : Scheduled p o s header launch z child)
    (name : Nat → Nat) (different : name 1 ≠ name 2) (yes : Bool) :
    let a := incoming s o launch
    let r := resultPool a z child yes
    Copies name o ∧ Aligned (view name) (baseTable name) a.tasks ∧
    Update (view name) (baseTable name) a.tasks (result name yes) r.tasks ∧
    Aligned (view name) (result name yes) r.tasks := by
  intro a r
  have copy := copies name different o
  have initial : Aligned (view name) (baseTable name) a.tasks := by
    refine ⟨copy.good,fun id => ?_⟩
    rw [copy.refs]
    exact (incomingCount h name id).symm
  have old : (view name).ids (a.tasks.read 1) = pair name := launchRefs h name
  have changed : Update (view name) (baseTable name) a.tasks (result name yes) r.tasks := by
    cases yes
    · refine Update.edit (i := 1) (dest := some (.live 10 (back z none))) (show 1 < 2 by decide) ?_
      rw [old]
      change SharedHeap.Balance _ _ _ ((view name).stack (back z (Post.selected false)))
      rw [replyRefs h]
      exact copy.rollback
    · refine Update.fork (i := 1) (dest := some (.live 10 (back z (some 2))))
        (child := .live 14 child) (show 1 < 2 by decide) ?_
      rw [old]
      change SharedHeap.Balance _ _ _ ((view name).stack (back z (Post.selected true)) ++
        (view name).stack child)
      rw [replyRefs h,childRefs h]
      exact copy.grant
  exact ⟨copy,initial,changed,(preserve initial changed).1⟩

theorem saved {q t : Start} {i tag : Nat} {name : Nat → Nat} {ext : SharedHeap.State}
    (aligned : Aligned (view name) ext a.tasks)
    (idx : i < a.tasks.next) (atQ : a.tasks.read i = some (.live tag q))
    (before : (view name).stack q = pair name) (after : (view name).stack t = pair name) :
    Aligned (view name) ext (a.resume i tag t).tasks := by
  refine (preserve aligned (Update.edit (i := i) (dest := some (.live tag t)) idx ?_)).1
  rw [atQ]
  simp only [View.ids,before,after]
  exact SharedHeap.Balance.refl aligned.good _

#print axioms selectedOwners

theorem parentOwners {yes : Bool} (h : Scheduled p o s header launch z child)
    (name : Nat → Nat) (different : name 1 ≠ name 2)
    (path : Post.validate p z (Post.selected yes) = some (stop,final)) :
    let r := resultPool (incoming s o launch) z child yes
    let t := Post.suspended z (Post.selected yes) stop
    Tasks.Reachable (combined p o (rest p (locateAt p o))) (.running s.firstPool)
      (.running (r.resume 1 10 t)) ∧
    Aligned (view name) (result name yes) (r.resume 1 10 t).tasks := by
  intro r t
  have aligned := (selectedOwners h name different yes).2.2.2
  obtain ⟨_,_,live,_,size,_⟩ := h.selected yes
  have idx : 1 < r.tasks.next := by rw [size]; split <;> decide
  exact ⟨(Post.parentTurn h path).1,
    saved (a := r) aligned idx live (replyRefs h name yes) (pauseRefs name _ _ _)⟩

theorem bothAligned [Goal.Meaning] {f : Func} {out : Goal.Out}
    (h : Scheduled p o s header launch z child)
    (name : Nat → Nat) (different : name 1 ≠ name 2)
    (path : Post.validate p z (Post.selected true) = some (stop,final))
    (check : EchoParent.Launch.inspect p = some (f,out)) (verified : Goal.EchoStart.verify p = true) :
    let m := combined p o (rest p (locateAt p o))
    let r := resultPool (incoming s o launch) z child true
    let t := Post.suspended z (Post.selected true) stop
    let first := r.resume 1 10 t
    ∃ w, let second := r.resume 2 14 w
         let u := first.resume 2 14 w
         Tasks.Reachable m (.running s.firstPool) (.running r) ∧
         Tasks.Step m (.running r) (.running first) ∧ Tasks.Step m (.running first) (.running u) ∧
         Tasks.Step m (.running r) (.running second) ∧ Tasks.Step m (.running second) (.running u) ∧
         Aligned (view name) (forkedTable name) first.tasks ∧
         Aligned (view name) (forkedTable name) second.tasks ∧
         Aligned (view name) (forkedTable name) u.tasks ∧
         ∀ id, (view name).count u.tasks id = (pair name).count id * 2 := by
  intro m r t first
  obtain ⟨_,_,_,w,_,d,steps⟩ := Post.bothOrders h path check verified
  obtain ⟨atFork,left,thenRight,right,thenLeft,_⟩ := steps
  obtain ⟨copy,_,_,aligned⟩ := selectedOwners h name different true
  have parent := (parentOwners h name different path).2
  have live : r.tasks.read 2 = some (.live 14 child) := (h.selected true).2.2.2.1
  have other : first.tasks.read 2 = some (.live 14 child) := live
  have servo := serviceRefs d name
  have initial := childRefs h name
  have next := saved (a := r) aligned (show 2 < 3 by decide) live initial servo
  have both := saved (a := first) parent (show 2 < 3 by decide) other initial servo
  refine ⟨w,atFork,left,thenRight,right,thenLeft,parent,next,both,fun id => ?_⟩
  have refs : (forkedTable name).refs.count id = (pair name ++ pair name).count id :=
    copy.grantedRefs.count_eq _
  rw [← both.count]
  change (forkedTable name).refs.count id = _
  rw [refs,List.count_append,Nat.mul_two]

#print axioms bothAligned

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Owners
