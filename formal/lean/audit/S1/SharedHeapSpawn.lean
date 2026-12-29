import SharedHeapSchedule
import SharedHeapFrames

/-! Transfer a concrete cloned alias to a child. A failed spawn drops
    the unused clone and retains the original. The handle-to-allocation
    map connects the task's scheduler handle to its Shared owner without
    equating the allocation identity and scheduler cell identifier. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Schedule
open SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {V F : Type} [DecidableEq V]

theorem forkOne {a : Tasks.Pool Bundle V} {m : Tasks.Machine Bundle V F}
    {q : Bundle} {h : Handle} {address : Handle → Nat} {tag childTag i : Nat}
    {s : State} {src slot dst : Nat} {xs : List Nat} {c : Cell} {rs : List Entry}
    (idx : i < a.tasks.next) (active : a.tasks.read i = some (.live tag q))
    (action : m.dispatch q = SharedCells.dispatch q [h] childTag)
    (valid : Aligned (bundle address) s a.tasks)
    (held : h ∈ q.cells) (link : address h = c.id)
    (found : pick src s.cells = some (.active slot xs c,rs))
    (vacant : free s dst = true) (oracle : Heap.Oracle) :
    let yes := launched a i tag childTag {cells := [h]} (SharedCells.resume q childTag)
    let no := a.resume i tag q
    Tasks.Rights.Transfer rights m q (SharedCells.dispatch q [h] childTag) ∧
    ∃ sent released, alias oracle s src dst = some sent ∧ drop sent dst = some released ∧
      sent.data = s.data ∧ released.data = s.data ∧ released.roots.Perm s.roots ∧
      Coupled m (bundle address) a s yes sent ∧ Coupled m (bundle address) a s no released ∧
      Aligned (bundle address) sent yes.tasks ∧ Aligned (bundle address) released no.tasks ∧
      (bundle address).count yes.tasks c.id = (bundle address).count a.tasks c.id + 1 ∧
      (∀ id, (bundle address).count no.tasks id = (bundle address).count a.tasks id) ∧
      (∀ out, Tasks.Fire m a i tag (m.dispatch q) out ↔
        out = .running no ∨ out = .running yes) := by
  intro yes no
  obtain ⟨sent,ran,add,count⟩ := cloneBalance valid.good found vacant oracle
  obtain ⟨step,_,_,roots,_,_⟩ := cloned valid.good found vacant oracle
  rw [ran] at step
  cases step
  let duplicate : State := {s with cells := .active dst (slot::xs) c::rs}
  have first : pick dst duplicate.cells = some (.active dst (slot::xs) c,rs) := by
    simp [duplicate,pick,Entry.roots]
  obtain ⟨released,discard,sub,_,_⟩ := releaseBalance add.kept.1 first
  obtain ⟨erased,_,_,smaller,_⟩ := dropped add.kept.1 first
  rw [discard] at erased
  cases erased
  have keep : Balance s duplicate [] ([h].map address) := by simp [link]; exact add
  obtain ⟨permit,_,ok⟩ := bundleFork idx active action (by simpa using held) valid.good keep
  have denied : Coupled m (bundle address) a s no (remove duplicate dst (.active dst (slot::xs) c) rs) :=
    declined idx active action ((add.trans sub).frame (q.cells.map address))
  have success := (preserve valid ok.localStep).1
  have failure := (preserve valid denied.localStep).1
  refine ⟨permit,_,_,ran,discard,rfl,?_,(smaller.trans roots).cons_inv,ok,denied,success,failure,?_,?_,?_⟩
  · simp [remove,SharedHeap.rest]
  · rw [← success.count,← valid.count]
    exact count
  · intro id
    rw [← failure.count,← valid.count]
    simpa using (add.trans sub).counts id
  · intro out
    rw [action]
    exact SharedCells.spawn m a i tag out

/-- A suspended stack supplies precisely the local list used in the
    scheduler balance, including references in its older activations. -/
def stacks (result : V → List Nat) : View Frames.Stack V := ⟨Frames.Stack.refs,result⟩

theorem stackStep {s t : State} {q dest : Frames.Stack} {i tag : Nat}
    {a : Tasks.Pool Frames.Stack V} {m : Tasks.Machine Frames.Stack V F} {result : V → List Nat}
    (idx : i < a.tasks.next) (active : a.tasks.read i = some (.live tag q))
    (action : m.dispatch q = .next dest)
    (prior : Aligned (stacks result) s a.tasks)
    (step : Balance s t q.refs dest.refs) :
    Coupled m (stacks result) a s (a.resume i tag dest) t ∧
    Aligned (stacks result) t (a.resume i tag dest).tasks := by
  have run := advance (view := stacks result) idx active action step
  exact ⟨run,(preserve prior run.localStep).1⟩

end Makoto.S1.Raw.Full.SharedHeap.Schedule
