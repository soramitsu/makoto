import HostCellPublish
import StatsRefinement

/-! The parent consumes a valid statistics value through the ordinary
    operand operation. The scheduler supplies a fresh mutex identity.
    The register with that identity is distinct from the moved store. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex
open Schema Raw.Full SharedCells
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {obs : Machine.Obs} {q : Node obs}
  {o : Heap.Oracle} {ctrl : Raw.Config Raw.Window} {s : Store} {j : Nat}

abbrev handle := EchoShared.mutexHandle

structure Change (obs : Machine.Obs) where
  value : Raw.Full.Value
  after : Node obs

def movedTo (q : Node obs) (c : Raw.Config Raw.Window) (t : Store) : Node obs :=
  ⟨c,HostBox.commit q.data ⟨t,q.data.next,q.data.stock⟩,q.aux⟩

def make (p : Schema.Program) (b : Raw.Budget) (q : Node obs) : Option (Change obs) := do
  guard (hole q 8 && (q.aux 7).isNone)
  let next ← advance p b q (.take 12 8 24 7)
  let (v,t) ← readOperand (store q) (.Move 7)
  guard (StatsRefinement.accepts p 2 v && EchoLock.statsValue v)
  let out := movedTo q next t
  guard (Calls.shape p out.data.host.calls)
  return ⟨v,out⟩

def created (d : Change obs) (j : Nat) : Node obs :=
  {d.after with aux := setSlot d.after.aux 8 (some (raw (handle j)))}

def issue (d : Change obs) : Action obs :=
  .newCell ⟨.mutex,2,d.value⟩ (created d)

def wrap (p : Schema.Program) (b : Raw.Budget) (o : Heap.Oracle) (q : Node obs) :
    Option (Node obs) := do
  let some (.mutex j) := q.aux 8 | none
  publish p b o q 13 9 34 8 (handle j)

def dispatch (p : Schema.Program) (b : Raw.Budget) (o : Heap.Oracle) (q : Node obs) :
    Option (Action obs) := do
  if let some d := make p b q then return issue d
  return .next (← wrap p b o q)

variable {d : Change obs}

structure Created (p : Schema.Program) (b : Raw.Budget) (q : Node obs) (d : Change obs) : Prop where
  empty : hole q 8 = true
  clear : q.aux 7 = none
  step : advance p b q (.take 12 8 24 7) = some d.after.ctrl
  moved : readOperand (store q) (.Move 7) = some (d.value,store d.after)
  before : (store q).locals[7]? = some d.value
  cleared : (store d.after).locals[7]? = some Raw.Full.empty
  kept : ∀ i, i ≠ 7 → (store d.after).locals[i]? = (store q).locals[i]?
  ordered : StatsRefinement.Valid p 2 d.value
  stats : EchoLock.statsValue d.value = true
  shape : Calls.shape p d.after.data.host.calls = true
  frame : d.after = movedTo q d.after.ctrl (store d.after)

theorem made (ok : make p b q = some d) : Created p b q d := by
  simp only [make,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true,
    Option.isNone_iff_eq_none,Prod.exists,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,⟨vacant,free⟩,next,ctrl,v,t,read,_,⟨decl,stats⟩,_,shape,rfl⟩ := ok
  obtain ⟨_,_,valid⟩ := StatsRefinement.accepted_iff.mp decl
  refine ⟨vacant,free,ctrl,read,?_,?_,?_,valid,stats,shape,rfl⟩
  all_goals
    simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Store.replace,Calls.guarded,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at read
    obtain ⟨x,load,_,⟨_,lt,rfl⟩,rfl,rfl⟩ := read
  · simp only [Raw.Full.load,locate,resolve,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq,
      Prod.exists,Prod.mk.injEq] at load
    obtain ⟨_,_,_,⟨_,root,_,rfl,_,got,_,_,rfl⟩,_,_,rfl⟩ := load
    simp [Raw.Full.get] at got
    rw [got] at root
    exact root
  · change ((store q).locals.set 7 Raw.Full.empty)[7]? = _
    simp [lt]
  · intro i ne
    change ((store q).locals.set 7 Raw.Full.empty)[i]? = _
    simp [Ne.symm ne]

theorem Created.separate (createdOk : Created p b q d) (safe : Separate q) (j : Nat) :
    Separate (created d j) := by
  intro i live
  change (store d.after).locals[i]? = _
  by_cases was : i = 7
  · subst i; exact createdOk.cleared
  rw [createdOk.kept i was]
  by_cases now : i = 8
  · subst i; exact eq_of_beq (Bool.and_eq_true_iff.mp createdOk.empty).1
  have prior := congrArg Node.aux createdOk.frame
  apply safe
  change ((setSlot d.after.aux 8 _ i)).isSome = true at live
  rw [prior] at live
  simpa only [movedTo,setSlot,if_neg now] using live

theorem next (first : make p b q = some d) (positive : 0 < j)
    (step : advance p b (created d j) (.take 13 9 34 8) = some ctrl)
    (empty : hole (created d j) 9 = true) (o : Heap.Oracle) :
    let u := created d j
    let t := published o u ctrl 9 8 (handle j)
    publish p b o u 13 9 34 8 (handle j) = some t ∧
    dispatch p b o u = some (.next t) := by
  let u := created d j
  have atSlot : u.aux 8 = some (raw (handle j)) := rfl
  have hole8 : (store u).locals[8]? = some Raw.Full.empty := by
    have root := made first
    change (store d.after).locals[8]? = _
    rw [root.kept 8 (by decide)]
    exact eq_of_beq (Bool.and_eq_true_iff.mp root.empty).1
  have result := publishOk step empty atSlot hole8
    (by simp [kind,raw,handle,EchoShared.mutexHandle,positive]) o
  have miss : make p b u = none := by
    simp [make,hole,atSlot,guard]
  refine ⟨result,?_⟩
  change dispatch p b o u = _
  simp [dispatch,miss,wrap,atSlot,raw,handle,EchoShared.mutexHandle]
  simp only [u,handle,EchoShared.mutexHandle] at result ⊢
  rw [result]
  rfl

#print axioms made
#print axioms next
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex
