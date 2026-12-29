import HostCellRunPair

/-! Classify finite sequences of continuing task selections after the
    second fork. Every shuffle of the available worker turns is executable. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Again
open Raw.Full Choices
set_option autoImplicit false
set_option maxHeartbeats 5100000

def turns (active : Bool) : Nat := if active then 3 else 0

variable {m : Mutex.Machine} {base r u : Table} {j k i : Nat} {yes : Bool}
    {ids : List Nat} {slot : Slot} {x : Int}

theorem Lane.turnsLeft (h : Lane m yes slot i) : i ≤ turns yes := by
  cases yes
  · exact Nat.le_of_eq h.2
  · exact h.bound

theorem Lane.available (h : Lane m yes (r.tasks.read j) i) (other : j ≠ Tasks.mainId)
    (wraps : m.wrap 3 = AtomicWords.add) (count : Count r x) (room : i < turns yes) :
    ∃ u : Table, Chosen m r j (.running u) := by
  cases yes
  · exact False.elim (Nat.not_lt_zero i room)
  · change Phase m _ _ at h
    generalize eq : r.tasks.read j = value at h
    cases h with
    | initial start _ => exact ⟨_,_,_,eq,by rw [start]; exact .next⟩
    | read close =>
      obtain ⟨k,act,_⟩ := close
      refine ⟨EchoCounter.after r j 14 2 3 .service k x,_,_,eq,?_⟩
      rw [act]
      exact (EchoCounter.transition wraps count).mpr rfl
    | reply ready =>
      refine ⟨{r with tasks := r.tasks.put j (some (.done 14 Raw.Full.unit))},_,_,eq,?_⟩
      rw [ready]
      exact .finish other
    | done => exact False.elim (Nat.lt_irrefl 3 room)

inductive Plays (m : Mutex.Machine) : Table → List Nat → Table → Prop where
  | nil (r : Table) : Plays m r [] r
  | cons {i : Nat} {r t u : Table} {ids : List Nat}
      (turn : Chosen m r i (.running t)) (tail : Plays m t ids u) : Plays m r (i::ids) u

def Fits (yes : Bool) (j k : Nat) (ids : List Nat) :=
  (∀ i ∈ ids, i = 2 ∨ i = 3) ∧ j + ids.count 2 ≤ 3 ∧ k + ids.count 3 ≤ turns yes

theorem Plays.reachable (go : Plays m r ids u) : Tasks.Reachable m (.running r) (.running u) := by
  suffices ∀ a, Tasks.Reachable m (.running a) (.running r) →
      Tasks.Reachable m (.running a) (.running u) from this r .refl
  induction go with
  | nil => exact fun _ x => x
  | cons turn _ ih =>
    obtain ⟨_,_,live,act⟩ := turn
    exact fun _ x => ih _ (.step x (.schedule live act))

theorem PairRun.all (h : PairRun m base r yes j k) (go : Plays m r ids u) :
    Fits yes j k ids ∧ PairRun m base u yes (j + ids.count 2) (k + ids.count 3) := by
  induction go generalizing j k with
  | nil =>
    exact ⟨⟨by simp,h.left.bound,h.right.turnsLeft⟩,h⟩
  | @cons i r t u ids go _ ih =>
    rcases h.move go with ⟨_,bad⟩ | ⟨rfl,_,eq,next⟩ | ⟨rfl,_,eq,next⟩
    · contradiction
    · cases eq
      obtain ⟨⟨only,a,b⟩,after⟩ := ih next
      simp only [Fits,List.forall_mem_cons,List.count_cons_self,List.count_cons_of_ne (by decide : 2 ≠ 3)]
      rw [show j + (ids.count 2 + 1) = j+1+ids.count 2 by omega]
      exact ⟨⟨⟨.inl trivial,only⟩,a,b⟩,after⟩
    · cases eq
      obtain ⟨⟨only,a,b⟩,after⟩ := ih next
      simp only [Fits,List.forall_mem_cons,List.count_cons_self,List.count_cons_of_ne (by decide : 3 ≠ 2)]
      rw [show k + (ids.count 3 + 1) = k+1+ids.count 3 by omega]
      exact ⟨⟨⟨.inr trivial,only⟩,a,b⟩,after⟩

theorem PairRun.possible (h : PairRun m base r yes j k) (fit : Fits yes j k ids) :
    ∃ u, Plays m r ids u := by
  induction ids generalizing j k r with
  | nil => exact ⟨r,.nil _⟩
  | cons i ids ih =>
    obtain ⟨only,left,right⟩ := fit
    rw [List.forall_mem_cons] at only
    obtain ⟨rfl|rfl,rest⟩ := only
    · simp only [List.count_cons_self,List.count_cons_of_ne (by decide : 2 ≠ 3)] at left right
      obtain ⟨u,go⟩ := h.left.available (by decide) h.wraps h.count (by change j < 3; omega)
      rcases h.move go with ⟨bad,_⟩|⟨_,_,eq,next⟩|⟨bad,_⟩
      · contradiction
      · cases eq
        obtain ⟨t,walk⟩ := ih next ⟨rest,by omega,right⟩
        exact ⟨t,.cons go walk⟩
      · contradiction
    · simp only [List.count_cons_self,List.count_cons_of_ne (by decide : 3 ≠ 2)] at left right
      obtain ⟨u,go⟩ := h.right.available (by decide) h.wraps h.count (by omega)
      rcases h.move go with ⟨bad,_⟩|⟨bad,_⟩|⟨_,_,eq,next⟩
      · contradiction
      · contradiction
      · cases eq
        obtain ⟨t,walk⟩ := ih next ⟨rest,left,by omega⟩
        exact ⟨t,.cons go walk⟩

#print axioms Lane.turnsLeft
#print axioms Lane.available
#print axioms Plays.reachable
#print axioms PairRun.all
#print axioms PairRun.possible
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Again
