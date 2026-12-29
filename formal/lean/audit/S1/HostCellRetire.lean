import HostCellDrained

/-! The main task's return discards its pool. This is a projection of the
    registry at that boundary, with no extra Tasks.Step. An external name
    belongs to a wrapper. The registry key names the resident payload.
    Erasing a key neither reuses it nor changes any other payload. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Lifetime.Retire
open Raw.Full SharedHeap
open HostReserve.VC.Package.Echo.Parent (root)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Cells := Tasks.Table (Tasks.Cell Raw.Full.Value)

def erase (name : Nat → Nat) (t : SharedHeap.State) (r : Cells) (j : Nat) : Option Cells :=
  if 0 < j ∧ j < r.next ∧ (r.read j).isSome ∧ t.refs.count (name j) = 0 then
    some (r.put j none)
  else none

variable {name : Nat → Nat} {a t : SharedHeap.State} {r u : Cells} {j : Nat}

theorem erased (ok : erase name t r j = some u) :
    0 < j ∧ j < r.next ∧ (r.read j).isSome ∧ t.refs.count (name j) = 0 ∧
    u.next = r.next ∧ u.read j = none ∧ (∀ i, i ≠ j → u.read i = r.read i) ∧
    ∀ valid, r.Valid valid → u.Valid valid := by
  unfold erase at ok
  split at ok <;> try contradiction
  rename_i h
  cases ok
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,rfl,if_pos rfl,fun _ ne => if_neg ne,
    fun _ v => v.erase j⟩

/-- A real drop is necessary for a live wrapper. If an alias survives,
    the scheduler cell remains resident and the payload stays unretired. -/
theorem release {src slot : Nat} {aliases : List Nat} {c : Cell} {rs : List Entry}
    (good : Good a) (held : SharedHeap.pick src a.cells = some (.active slot aliases c,rs))
    (identity : c.id = name j) (lo : 0 < j) (hi : j < r.next) (live : (r.read j).isSome) :
    ∃ b, SharedHeap.drop a src = some b ∧ Balance a b [name j] [] ∧
      a.refs.count (name j) = b.refs.count (name j) + 1 ∧ erase name a r j = none ∧
      (erase name b r j = some (r.put j none) ↔ a.refs.count (name j) = 1) ∧
      (a.refs.count (name j) = 1 → b.data.store.retired = c.ids ++ a.data.store.retired) ∧
      (1 < a.refs.count (name j) → erase name b r j = none ∧
        b.data.store.retired = a.data.store.retired) := by
  obtain ⟨b,step,bal,count,retired⟩ := releaseBalance good held
  rw [identity] at bal count retired
  refine ⟨b,step,bal,count,?_,?_,?_,?_⟩
  · simp [erase,count]
  · simp [erase,lo,hi,live,count]
  · intro last
    simpa [last] using retired
  · intro more
    have survives : b.refs.count (name j) ≠ 0 := by omega
    exact ⟨by simp [erase,survives],by simpa [Nat.ne_of_gt more] using retired⟩

structure Result where
  before : SharedHeap.State
  after : SharedHeap.State
  cells : Cells

/-- Inspect the only task and replay the refusal. Erase the unwrapped
    counter if it exists, then the mutex. The first refusal created no
    wrapper. The second releases the parent's sole mutex wrapper. -/
def finish (p : Schema.Program) (name : Nat → Nat) (pool : Table) : Option Result := do
  guard (pool.tasks.next == 2 && (pool.tasks.read 0).isNone)
  let some (.live 10 q) := pool.tasks.read 1 | none
  let a ← inspect name q
  let second := q.data.next == 2
  let (dest,some status) ← unwrap p root.budget q (if second then .atomic else .mutex) | none
  guard (status == number 2 .U8 && (List.range 48).all fun i => (dest.aux i).isNone)
  let some ⟨.mutex,2,v⟩ := pool.cells.read 1 | none
  guard (v == EchoLock.stats 0 0 && pool.cells.next == q.data.next + 1)
  let (t,cells) ← if second then do
      let some ⟨.atomic,3,w⟩ := pool.cells.read 2 | none
      guard (w == EchoCounter.word 0)
      let u ← SharedHeap.drop a 14
      let t ← SharedHeap.drop u 12
      pure (t,← erase name t pool.cells 2)
    else do
      let t ← SharedHeap.drop a 9
      pure (t,pool.cells)
  guard (t.cells.isEmpty && t.refs.isEmpty && t.data.next == q.data.next &&
    t.data.store.retired == (if second then [name 1] else []))
  return ⟨a,t,← erase name t cells 1⟩

#print axioms erased
#print axioms release
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Lifetime.Retire
