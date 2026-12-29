import HostCellRacePair

/-! Carry the uniform bound through the seven forced startup actions
    and all branches of the fork. The worker's two possible start
    tables have different remaining budgets. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Race
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Choices Decision
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

variable {m : Mutex.Machine} {a r : Table} {t : State} {k n : Nat}
    {z child w : Start} {deny accept : Post.Config} {handler : Service}

theorem relax (h : Ends m n t) : Ends m (n+1) t := by
  induction h with
  | limit => exact .limit
  | progress live _ ih => exact .progress live ih

theorem forced (before : Forced m r k t) (after : Ends m n t) :
    Ends m (k+n) (.running r) := by
  induction before generalizing n with
  | start => simpa using after
  | step _ unique ih =>
    rw [Nat.succ_add,← Nat.add_succ]
    apply ih
    refine .progress ⟨_,(unique _).mpr rfl⟩ ?_
    intro y step
    rwa [(unique _).mp step]

theorem fork (rows : Exhaustive m r z child w deny accept handler)
    (left : Ends m 4 (.running ((resultPool r z child true).resume 2 14 w)))
    (right : Ends m 3 (.running (((resultPool r z child true).resume 1 10 (held z true accept)).resume 2 14 w))) :
    Ends m 6 (.running r) := by
  have parent : Ends m 4 (.running ((resultPool r z child true).resume 1 10 (held z true accept))) := by
    refine .progress ⟨_,(Choices.remaining rows.parentFirst).mpr (.inl rfl)⟩ ?_
    intro out step
    rcases (Choices.remaining rows.parentFirst).mp step with rfl|rfl
    · exact .limit
    · exact right
  have grant : Ends m 5 (.running (resultPool r z child true)) := by
    refine .progress ⟨_,(firstSteps rows.granted).mpr (.inl rfl)⟩ ?_
    intro out step
    rcases (firstSteps rows.granted).mp step with rfl|rfl
    · exact parent
    · exact left
  have denyAt : Ends m 5 (.running (resultPool r z child false)) := by
    refine .progress ⟨_,(onlyStep rows.refused).mpr rfl⟩ ?_
    intro out step
    cases (onlyStep rows.refused).mp step
    refine .progress ⟨_,(paused rows.closed).mpr (.inl rfl)⟩ ?_
    intro out step
    rcases (paused rows.closed).mp step with rfl|⟨_,no,_⟩
    · exact .limit
    · contradiction
  refine .progress ⟨_,(forkStep rows.start).mpr (.inl rfl)⟩ ?_
  intro out step
  rcases (forkStep rows.start).mp step with rfl|rfl
  · exact denyAt
  · exact grant

#print axioms forced
#print axioms fork

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Race
