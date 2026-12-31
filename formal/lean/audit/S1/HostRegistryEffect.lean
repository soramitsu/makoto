import HostRegistrySwitch

/-! Account for every local effect, including the failed allocation
    and detach paths. A successful allocation uses a fresh number. -/
namespace Makoto.S1.Cooperative.Network.Registry
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {P Q : Nat → Prop} {c : Codes V}

theorem spawnSlots (ok : Valid P s) (grant : Bool)
    (send : ∀ i, i < s.next → P i → Q i)
    (birth : (spawn s grant).next ≠ s.next → Q s.next) :
    Valid Q (spawn s grant) := by
  have old : Valid Q s := ⟨ok.1,lift ok.2 (Nat.le_refl _) (fun i _ => send i)⟩
  obtain ⟨live,unique,pos,lt,has,others⟩ := head.mp old
  unfold spawn at birth ⊢
  split
  · rename_i yes
    rw [if_pos yes] at birth
    have fresh := birth (Nat.succ_ne_self _)
    have absent : s.next ∉ ids s.rest := fun h => Nat.lt_irrefl _ (below others s.next h)
    have reserve : Listed Q (s.next + 1) (save s {id := s.next}).rest := by
      refine permuted ?_ (saved _ _)
      refine cons.mpr ⟨absent,Nat.lt_trans pos lt,Nat.lt_succ_self _,fun _ => fresh,?_⟩
      exact lift others (Nat.le_succ _) (fun _ _ _ h => h)
    have alone : s.current.id ∉ ids (save s {id := s.next}).rest := by
      intro mem
      have seen := ((saved s {id := s.next}).map (fun t => t.status.id)).mem_iff.mp mem
      rcases List.mem_cons.mp seen with eq | was
      · exact (Nat.ne_of_lt lt) eq
      · exact unique was
    exact head.mpr ⟨live,alone,pos,Nat.lt_succ_of_lt lt,has,reserve⟩
  · exact old

theorem joined (ok : Valid P s) (i : Nat) (join : Bool) :
    Valid P (joinOrDetach s i join) := by
  unfold joinOrDetach
  split
  · exact ok
  · split
    · exact removed ok i
    · split
      · rw [head] at ok ⊢; exact ok
      · exact update ok i (fun m => {m with detached := true}) (fun _ => ⟨rfl,rfl⟩)

theorem unlocked (ok : Valid P s) (v : V) : Valid P (unlock s v) := by
  unfold unlock
  split
  · exact ok
  · split <;> exact ok

variable [DecidableEq V]

theorem localSync (ok : Valid P s) (c : Codes V) (a : Answer V) (op : Schema.SyncOp) :
    Valid P (sync c s a op) := by
  cases op with
  | TaskJoin => exact joined ok _ true
  | TaskDetach => exact joined ok _ false
  | TaskUnpark =>
    simp only [sync]
    split
    · rw [head] at ok ⊢; exact ok
    · apply update ok a.arg (unpark c)
      intro x
      unfold unpark
      (repeat' split) <;> exact ⟨rfl,rfl⟩
  | TaskPark =>
    apply blocked ok (park c s.now a.arg s.current)
    unfold park
    (repeat' split) <;> exact ⟨rfl,rfl⟩
  | TaskCancel =>
    apply update ok a.arg (cancel c)
    intro x
    unfold cancel
    split <;> exact ⟨rfl,rfl⟩
  | TaskYield | TaskCurrent | TaskId | RuntimeWorkers | AtomicNew | MutexNew => exact ok
  | _ => simp only [sync]; split <;> exact ok

theorem localEffect (ok : Valid P s) (c : Codes V) (a : Answer V) (op : Op)
    (send : ∀ i, i < s.next → P i → Q i)
    (birth : ∀ fid, op = .spawn fid → (effect c s a op).next ≠ s.next → Q s.next) :
    Valid Q (effect c s a op) := by
  have old : Valid Q s := ⟨ok.1,lift ok.2 (Nat.le_refl _) (fun i _ => send i)⟩
  cases op with
  | spawn fid => exact spawnSlots ok _ send (birth fid rfl)
  | sync o => exact localSync old c a o
  | sleep r =>
    apply blocked old (sleep c s.now a.arg r s.current)
    dsimp only [sleep]
    (repeat' split) <;> exact ⟨rfl,rfl⟩
  | enterLock => simp only [effect]; split <;> exact old
  | _ => exact old

#print axioms spawnSlots
#print axioms joined
#print axioms unlocked
#print axioms localSync
#print axioms localEffect
end Makoto.S1.Cooperative.Network.Registry
