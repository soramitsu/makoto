import HostCellChoicesAll

/-! A decreasing scheduler prefix. Reachability and progress hold at
    every listed pool, including the parent retry when the worker has
    not run yet. Any other outcome requires firing the actual service. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Choices
open Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 3600000

inductive Stage (r : Table) (z child w : Start) (deny accept : Post.Config) :
    Table → Nat → Prop where
  | fork : Stage r z child w deny accept r 3
  | refused : Stage r z child w deny accept (resultPool r z child false) 1
  | closed : Stage r z child w deny accept
      ((resultPool r z child false).resume 1 10 (held z false deny)) 0
  | granted : Stage r z child w deny accept (resultPool r z child true) 2
  | parentFirst : Stage r z child w deny accept
      ((resultPool r z child true).resume 1 10 (held z true accept)) 1
  | childFirst : Stage r z child w deny accept ((resultPool r z child true).resume 2 14 w) 1
  | together : Stage r z child w deny accept
      (((resultPool r z child true).resume 1 10 (held z true accept)).resume 2 14 w) 0

variable {m : Mutex.Machine} {r a : Table} {z child w : Start}
  {deny accept : Post.Config} {n : Nat} {service : Service} {t : State}

theorem reachable (h : Exhaustive m r z child w deny accept service)
    (atPool : Stage r z child w deny accept a n) :
    Tasks.Reachable m (.running r) (.running a) ∧ a.cells = r.cells := by
  have no := Tasks.Reachable.step .refl ((forkStep h.start).mpr (.inl rfl))
  have yes := Tasks.Reachable.step .refl ((forkStep h.start).mpr (.inr rfl))
  have first := yes.step ((firstSteps h.granted).mpr (.inl rfl))
  cases atPool with
  | fork => exact ⟨.refl,rfl⟩
  | refused => exact ⟨no,rfl⟩
  | closed => exact ⟨no.step ((onlyStep h.refused).mpr rfl),rfl⟩
  | granted => exact ⟨yes,rfl⟩
  | parentFirst => exact ⟨first,rfl⟩
  | childFirst => exact ⟨yes.step ((firstSteps h.granted).mpr (.inr rfl)),rfl⟩
  | together => exact ⟨first.step ((remaining h.parentFirst).mpr (.inr rfl)),rfl⟩

theorem progress (h : Exhaustive m r z child w deny accept service)
    (atPool : Stage r z child w deny accept a n) :
    ∃ u, Tasks.Step m (.running a) u := by
  cases atPool with
  | fork => exact ⟨_,(forkStep h.start).mpr (.inl rfl)⟩
  | refused => exact ⟨_,(onlyStep h.refused).mpr rfl⟩
  | closed => exact ⟨_,(paused h.closed).mpr (.inl rfl)⟩
  | granted => exact ⟨_,(firstSteps h.granted).mpr (.inl rfl)⟩
  | parentFirst => exact ⟨_,(remaining h.parentFirst).mpr (.inl rfl)⟩
  | childFirst => exact ⟨_,(entered h.childFirst).mpr (.inl rfl)⟩
  | together => exact ⟨_,(paused h.together).mpr (.inl rfl)⟩

/-- Each edge decreases the number of remaining scheduler turns, fires
    the parent cutoff, or explicitly hands off to task 2. The rank counts
    scheduler actions only, independently of the raw ticks. -/
theorem everyStep (h : Exhaustive m r z child w deny accept service)
    (atPool : Stage r z child w deny accept a n) (run : Tasks.Step m (.running a) t) :
    (∃ b k, t = .running b ∧ Stage r z child w deny accept b k ∧ k < n) ∨
    (t = .fault .limit ∧ Chosen m a 1 t) ∨
    (a.tasks.read 2 = some (.live 14 w) ∧ Tasks.Fire m a 2 14 (service w) t) := by
  cases atPool with
  | fork =>
    rcases (forkStep h.start).mp run with rfl|rfl
    · exact .inl ⟨_,_,rfl,.refused,by decide⟩
    · exact .inl ⟨_,_,rfl,.granted,by decide⟩
  | refused =>
    exact .inl ⟨_,_,(onlyStep h.refused).mp run,.closed,by decide⟩
  | closed =>
    rcases (paused h.closed).mp run with rfl|⟨_,eq,_⟩
    · exact .inr (.inl ⟨rfl,(h.closed.choices _ _).mpr (.inl ⟨rfl,.fault⟩)⟩)
    · contradiction
  | granted =>
    rcases (firstSteps h.granted).mp run with rfl|rfl
    · exact .inl ⟨_,_,rfl,.parentFirst,by decide⟩
    · exact .inl ⟨_,_,rfl,.childFirst,by decide⟩
  | parentFirst =>
    rcases (remaining h.parentFirst).mp run with rfl|rfl
    · exact .inr (.inl ⟨rfl,(h.parentFirst.choices _ _).mpr (.inl ⟨rfl,.fault⟩)⟩)
    · exact .inl ⟨_,_,rfl,.together,by decide⟩
  | childFirst =>
    rcases (entered h.childFirst).mp run with rfl|serviceStep
    · rw [← Post.resumeCommutes]
      exact .inl ⟨_,_,rfl,.together,by decide⟩
    · exact .inr (.inr ⟨rfl,serviceStep⟩)
  | together =>
    rcases (paused h.together).mp run with rfl|⟨_,eq,serviceStep⟩
    · exact .inr (.inl ⟨rfl,(h.together.choices _ _).mpr (.inl ⟨rfl,.fault⟩)⟩)
    · cases eq
      exact .inr (.inr ⟨rfl,serviceStep⟩)

theorem otherFault {why : Raw.Full.Fault}
    (h : Exhaustive m r z child w deny accept service)
    (atPool : Stage r z child w deny accept a n)
    (run : Tasks.Step m (.running a) (.fault why)) (ne : why ≠ .limit) :
    a.tasks.read 2 = some (.live 14 w) ∧ Tasks.Fire m a 2 14 (service w) (.fault why) := by
  rcases everyStep h atPool run with ⟨_,_,eq,_⟩|⟨eq,_⟩|live
  · contradiction
  · cases eq; contradiction
  · exact live

#print axioms reachable
#print axioms progress
#print axioms everyStep
#print axioms otherFault
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Choices
