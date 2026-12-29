import HostCellRunInterleave

/-! A finite turn bound applies without fairness. A parent can always
    end the run and a worker turn consumes one of the remaining slots. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Again
open Raw.Full Choices
set_option autoImplicit false
set_option maxHeartbeats 5600000

variable {m : Mutex.Machine} {base r u : Table} {j k n i : Nat} {yes : Bool}
    {path : Nat → Choices.State} {ids : Nat → Nat} {order : List Nat}

theorem PairRun.bound (h : PairRun m base r yes j k)
    (go : Decision.Run m path ids n) (beg : path i = .running r) :
    n ≤ i + (3-j) + (turns yes-k) + 1 := by
  suffices ∀ a : Nat, (3-j) + (turns yes-k) ≤ a → n ≤ i + a + 1 by
    have := this _ (Nat.le_refl _)
    omega
  intro a
  induction a using Nat.strongRecOn generalizing r i j k with
  | ind a ih =>
    intro cap
    by_cases long : i + 1 < n
    · obtain ⟨u,later,chosen⟩ := go.continues beg long
      rcases h.move chosen with ⟨_,stop⟩|⟨_,_,eq,after⟩|⟨_,_,eq,after⟩
      · contradiction
      · cases eq
        have enough := after.left.turnsLeft
        change j+1 ≤ 3 at enough
        have := ih ((3-(j+1)) + (turns yes-k)) (by omega) after later (Nat.le_refl _)
        omega
      · cases eq
        have enough := after.right.turnsLeft
        have := ih ((3-j) + (turns yes-(k+1))) (by omega) after later (Nat.le_refl _)
        omega
    · omega

theorem Lane.finished {slot : Slot} (h : Lane m yes slot (turns yes)) :
    slot = if yes then some (.done 14 Raw.Full.unit) else none := by
  cases yes
  · exact h.1
  · change Phase m slot 3 at h
    cases h; rfl

theorem PairRun.finished (h : PairRun m base r yes 0 0)
    (go : Plays m r order u) (one : order.count 2 = 3) (two : order.count 3 = turns yes) :
    u.tasks.read 2 = some (.done 14 Raw.Full.unit) ∧
    u.tasks.read 3 = (if yes then some (.done 14 Raw.Full.unit) else none) ∧
    Count u (if yes then 2 else 1) ∧
    ∀ id out, Chosen m u id out ↔ id = 1 ∧ out = .fault .limit := by
  have after := (h.all go).2
  rw [one,two,Nat.zero_add,Nat.zero_add] at after
  have left : u.tasks.read 2 = some (.done 14 Raw.Full.unit) := after.left.finished
  have right := after.right.finished
  refine ⟨left,right,?_,fun id out => ⟨fun move => ?_,?_⟩⟩
  · have count := after.count
    cases yes <;> exact count
  · rcases after.move move with parent|⟨_,_,_,next⟩|⟨_,_,_,next⟩
    · exact parent
    · have := next.left.bound; omega
    · have := next.right.turnsLeft; omega
  · rintro ⟨rfl,rfl⟩; exact after.progress

def Complete (m : Mutex.Machine) (r : Table) (yes : Bool) : Prop :=
  PairRun m r r yes 0 0 ∧
  (∀ order, (∃ u, Plays m r order u) ↔ Fits yes 0 0 order) ∧
  (∀ path ids n, path 0 = .running r → Decision.Run m path ids n → n ≤ if yes then 7 else 4) ∧
  (∀ out, Tasks.Reachable m (.running r) out → Decision.Stopped m out → out = .fault .limit) ∧
  ∃ u, Tasks.Reachable m (.running r) (.running u) ∧
    u.tasks.read 2 = some (.done 14 Raw.Full.unit) ∧
    u.tasks.read 3 = (if yes then some (.done 14 Raw.Full.unit) else none) ∧
    Count u (if yes then 2 else 1) ∧
    ∀ id out, Chosen m u id out ↔ id = 1 ∧ out = .fault .limit

theorem complete (h : PairRun m r r yes 0 0) : Complete m r yes := by
  refine ⟨h,fun _ => ⟨fun ⟨_,run⟩ => (h.all run).1,h.possible⟩,
    fun path ids n beg go => ?_,fun _ => h.terminal,?_⟩
  · have bound := h.bound go beg
    cases yes <;> exact bound
  · let order := if yes then [2,3,2,3,2,3] else [2,2,2]
    have size : Fits yes 0 0 order ∧ order.count 2 = 3 ∧ order.count 3 = turns yes := by
      unfold order
      cases yes <;> simp [Fits,turns]
    obtain ⟨u,run⟩ := h.possible size.1
    exact ⟨u,run.reachable,h.finished run size.2.1 size.2.2⟩

#print axioms PairRun.bound
#print axioms Lane.finished
#print axioms PairRun.finished
#print axioms complete
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Again
