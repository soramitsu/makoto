import HostRegistryPending

/-! The selected task and every other unfinished task remain
    represented. A live return removes only its own stack. -/
namespace Makoto.S1.Cooperative.Network.Registry
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {P Q : Nat → Prop} {c : Codes V}

variable {i : Nat}

theorem switchPresent (ok : Valid P s) (h : Present s i)
    (live : (switchOut c s).stop = .live) : Present (switchOut c s) i := by
  unfold switchOut at *
  cases shut : s.stop <;> rw [shut] at live <;> try exact h
  refine selected ?_ live
  obtain ⟨t,mem,id,empty⟩ := (present ok).mp h
  exact ⟨t,(saved s s.current).mem_iff.mpr mem,id,empty⟩

theorem workerReturn (h : Present s i) (ne : i ≠ s.current.id) (v : V)
    (live : (finish c s v).stop = .live) : Present (finish c s v) i := by
  have other := h.resolve_left ne
  unfold finish at live ⊢
  split
  · split at live <;> contradiction
  · rename_i away
    rw [if_neg away] at live
    refine selected ?_ live
    split
    · exact replacePending _ (fun m => m.woken v) (fun _ => ⟨rfl,rfl⟩) other
    · split
      · exact other
      · exact put _ other

theorem spawnOld (h : Present s i) (grant : Bool) : Present (spawn s grant) i := by
  unfold spawn
  split
  · exact h.imp_right (put {id := s.next})
  · exact h

theorem spawnNew (grant : Bool) (next : (spawn s grant).next ≠ s.next) :
    Present (spawn s grant) s.next := by
  unfold spawn at next ⊢
  split
  · right
    exact ⟨⟨{id := s.next},()⟩,(saved s _).mem_iff.mpr (.head _),rfl,rfl⟩
  · rename_i no
    rw [if_neg no] at next
    exact (next rfl).elim

theorem installWake (r : Meta V × Option V) (h : Present s i)
    (same : r.1.id = s.current.id) : Present (block s r) i := by
  have yes : Present {s with current := r.1} i := h.imp_left (fun eq => eq.trans same.symm)
  unfold block record
  split <;> exact yes

theorem afterUnlock (h : Present s i) (v : V) : Present (unlock s v) i := by
  unfold unlock
  split
  · exact h
  · split <;> exact h

variable [DecidableEq V]

theorem syncPresent (ok : Valid P s) (h : Present s i) (c : Codes V)
    (a : Answer V) (op : Schema.SyncOp) : Present (sync c s a op) i := by
  cases op with
  | TaskJoin => exact retained ok h _ true
  | TaskDetach => exact retained ok h _ false
  | TaskUnpark =>
    simp only [sync]
    split
    · exact h
    · apply replacePresent a.arg (unpark c) _ h
      intro x
      unfold unpark
      (repeat' split) <;> exact ⟨rfl,rfl⟩
  | TaskPark =>
    apply installWake (park c s.now a.arg s.current) h
    unfold park
    (repeat' split) <;> rfl
  | TaskCancel =>
    apply replacePresent a.arg (cancel c) _ h
    intro x
    unfold cancel
    split <;> exact ⟨rfl,rfl⟩
  | TaskYield | TaskCurrent | TaskId | RuntimeWorkers | AtomicNew | MutexNew => exact h
  | _ => simp only [sync]; split <;> exact h

theorem effectPresent (ok : Valid P s) (h : Present s i) (c : Codes V)
    (a : Answer V) (op : Op) : Present (effect c s a op) i := by
  cases op with
  | spawn => exact spawnOld h _
  | sync o => exact syncPresent ok h c a o
  | sleep r =>
    apply installWake (sleep c s.now a.arg r s.current) h
    dsimp only [sleep]
    (repeat' split) <;> rfl
  | enterLock => simp only [effect]; split <;> exact h
  | _ => exact h

#print axioms switchPresent
#print axioms workerReturn
#print axioms spawnOld
#print axioms spawnNew
#print axioms syncPresent
#print axioms effectPresent
end Makoto.S1.Cooperative.Network.Registry
