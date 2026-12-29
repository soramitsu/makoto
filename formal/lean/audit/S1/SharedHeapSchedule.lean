import SharedHeapTasks
import SharedCells

/-! Couple local reference updates to the existing task scheduler.
    Every step has to be an actual scheduler step. Its local balance
    refers only to participating slots. No scheduling order is fixed. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {Q V F : Type} [DecidableEq V] {view : View Q V} {s t u : State}
    {a b r : Tasks.Pool Q V} {m : Tasks.Machine Q V F} {i tag : Nat} {q : Q}

structure Coupled (m : Tasks.Machine Q V F) (view : View Q V)
    (a : Tasks.Pool Q V) (s : State) (b : Tasks.Pool Q V) (t : State) : Prop where
  fired : Tasks.Step m (.running a) (.running b)
  localStep : Update view s a.tasks t b.tasks

inductive Trace (m : Tasks.Machine Q V F) (view : View Q V)
    (a : Tasks.Pool Q V) (s : State) : Tasks.Pool Q V → State → Prop where
  | start : Trace m view a s a s
  | step {b r : Tasks.Pool Q V} {t u : State} : Trace m view a s b t → Coupled m view b t r u → Trace m view a s r u

theorem interleaved (initial : Aligned view s a.tasks) (steps : Trace m view a s b t) :
    Tasks.Reachable m (.running a) (.running b) ∧ Aligned view t b.tasks ∧ t.books.Perm s.books := by
  induction steps with
  | start => exact ⟨.refl,initial,.refl _⟩
  | step _ move ih =>
    obtain ⟨reach,ok,paid⟩ := ih
    obtain ⟨after,perm⟩ := preserve ok move.localStep
    exact ⟨.step reach move.fired,after,perm.trans paid⟩

theorem advance {dest : Q} (idx : i < a.tasks.next)
    (active : a.tasks.read i = some (.live tag q)) (action : m.dispatch q = .next dest)
    (localStep : Balance s t (view.stack q) (view.stack dest)) :
    Coupled m view a s (a.resume i tag dest) t := by
  refine ⟨.schedule active ?_,.edit idx ?_⟩
  · rw [action]; exact .next
  · rw [active]; exact localStep

def launched (a : Tasks.Pool Q V) (i tag childTag : Nat) (child : Q)
    (restore : Option Nat → Q) : Tasks.Pool Q V :=
  {a with tasks := (a.resume i tag (restore (some a.tasks.next))).tasks.push (.live childTag child)}

theorem spawned {childTag : Nat} {child : Q} {restore : Option Nat → Q}
    (idx : i < a.tasks.next) (active : a.tasks.read i = some (.live tag q))
    (action : m.dispatch q = .spawn childTag child restore)
    (localStep : Balance s t (view.stack q)
      (view.stack (restore (some a.tasks.next)) ++ view.stack child)) :
    Coupled m view a s (launched a i tag childTag child restore) t := by
  refine ⟨.schedule active ?_,.fork idx ?_⟩
  · rw [action]; exact .spawnYes
  · rw [active]; exact localStep

theorem declined {childTag : Nat} {child : Q} {restore : Option Nat → Q}
    (idx : i < a.tasks.next) (active : a.tasks.read i = some (.live tag q))
    (action : m.dispatch q = .spawn childTag child restore)
    (localStep : Balance s t (view.stack q) (view.stack (restore none))) :
    Coupled m view a s (a.resume i tag (restore none)) t := by
  refine ⟨.schedule active ?_,.edit idx ?_⟩
  · rw [action]; exact .spawnNo
  · rw [active]; exact localStep

/-- A moved capture may be split between caller and child, but each
    reference must occur exactly as often as it did before the split. -/
theorem capture {childTag : Nat} {child : Q} {restore : Option Nat → Q}
    (idx : i < a.tasks.next) (active : a.tasks.read i = some (.live tag q))
    (action : m.dispatch q = .spawn childTag child restore)
    (same : Balance s t [] [])
    (partition : (view.stack (restore (some a.tasks.next)) ++ view.stack child).Perm
      (view.stack q)) :
    Coupled m view a s (launched a i tag childTag child restore) t :=
  spawned idx active action ((same.frame (view.stack q)).reorder (.refl _) partition)

theorem finished {v : V} (idx : i < a.tasks.next)
    (active : a.tasks.read i = some (.live tag q)) (action : m.dispatch q = .ret v)
    (other : i ≠ Tasks.mainId) (localStep : Balance s t (view.stack q) (view.result v)) :
    Coupled m view a s {a with tasks := a.tasks.put i (some (.done tag v))} t := by
  refine ⟨.schedule active ?_,.edit idx ?_⟩
  · rw [action]; exact .finish other
  · rw [active]; exact localStep

theorem joined {v : V} {restore : V → Q} {w workerTag : Nat} (idx : i < a.tasks.next)
    (active : a.tasks.read i = some (.live tag q)) (action : m.dispatch q = .join w workerTag restore)
    (atWorker : w < a.tasks.next) (done : a.tasks.read w = some (.done workerTag v))
    (localStep : Balance s t (view.stack q ++ view.result v) (view.stack (restore v))) :
    Coupled m view a s {a with tasks := (a.resume i tag (restore v)).tasks.put w none} t := by
  have other : w ≠ i := by rintro rfl; rw [active] at done; cases done
  refine ⟨.schedule active ?_,.reap idx atWorker other ?_⟩
  · rw [action]; exact .join done
  · rw [active,done]; exact localStep

open SharedCells

def bundle (address : Handle → Nat) : View Bundle V :=
  ⟨fun q => q.cells.map address,fun _ => []⟩

/-- Existing SharedCells.dispatch keeps the parent handles. Each
    retained handle sent to a worker therefore costs a clone. -/
theorem bundleFork {q : Bundle} {a : Tasks.Pool Bundle V} {m : Tasks.Machine Bundle V F}
    {address : Handle → Nat} {copies : List Handle} {childTag : Nat}
    (idx : i < a.tasks.next) (active : a.tasks.read i = some (.live tag q))
    (action : m.dispatch q = SharedCells.dispatch q copies childTag)
    (permitted : copies ⊆ q.cells) (good : Good s)
    (clones : Balance s t [] (copies.map address)) :
    Tasks.Rights.Transfer rights m q (SharedCells.dispatch q copies childTag) ∧
    Coupled m (bundle address) a s (a.resume i tag q) s ∧
    Coupled m (bundle address) a s
      (launched a i tag childTag {cells := copies} (SharedCells.resume q childTag)) t := by
  refine ⟨(transfer m).mpr permitted,declined idx active action (Balance.refl good _),?_⟩
  apply spawned idx active action
  exact (clones.frame (q.cells.map address)).reorder (.refl _) List.perm_append_comm

end Makoto.S1.Raw.Full.SharedHeap.Schedule
