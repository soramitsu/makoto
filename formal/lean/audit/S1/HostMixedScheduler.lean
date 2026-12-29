import HostMixedBudget
import HostCellEntryEcho

/-! A forced setup path removes no choice of the scheduler.
    Its running states always have a next step. Only the suffix
    from the last state needs a safety and progress proof. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192


namespace Startup
open HostReserve.VC.Package.Echo.Parent (root emptyObs inputsAt)
open Mutex.Accept.Choices (Forced)
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {drivers : Drivers}

variable {obs : Machine.Obs} {m : Driver obs} {x y : PoolState obs}

def After (m : Driver obs) (x : PoolState obs) (good : PoolState obs → Prop) : Prop :=
  ∀ z, Tasks.Reachable m x z → good z

theorem front (path : Tasks.Reachable m x y) :
    y = x ∨ ∃ u, Tasks.Step m x u ∧ Tasks.Reachable m u y := by
  induction path with
  | refl => exact Or.inl rfl
  | step _ move prior =>
    rcases prior with rfl | ⟨u,next,tail⟩
    · exact Or.inr ⟨_,move,.refl⟩
    · exact Or.inr ⟨u,next,.step tail move⟩

theorem later {good : PoolState obs → Prop} (prior : Tasks.Reachable m x y)
    (safe : After m x good) : After m y good := by
  intro z path
  apply safe
  induction path with
  | refl => exact prior
  | step _ move ih => exact .step ih move

theorem shift {driver : Mutex.Machine} {table : Mutex.Table} {n : Nat}
    {last : PoolState emptyObs} {good : PoolState emptyObs → Prop}
    (h : Forced driver table n last)
    (running : ∀ r z, Tasks.Step driver (.running r) z → good (.running r)) :
    After driver (.running table) good ↔ After driver last good := by
  refine ⟨later h.reached,?_⟩
  induction h with
  | start => exact id
  | @step n r out _ fixed ih =>
    intro safe
    apply ih
    intro z path
    rcases front path with rfl | ⟨u,next,tail⟩
    · exact running _ _ ((fixed out).mpr rfl)
    · cases (fixed u).mp next
      exact safe z tail

variable [Meaning] {a : HostBox.Request obs} {rest : Driver obs} {q : Node obs}
    {c : Raw.Config Raw.Window} {t : Store}

def job (p : Schema.Program) (f : Func) (a : HostBox.Request obs)
    (rest : Driver obs) (out : PoolState obs) :=
  Entry.Post p f a rest (.jobs out)

theorem continues {r : Pool obs} {z : PoolState obs}
    (step : Tasks.Step (machine p a.budget a.oracle rest) (.running r) z) :
    job p f a rest (.running r) :=
  ⟨by simp,by simp,⟨fun stuck => False.elim (stuck _ (.jobs step)),
    fun h => by simp at h⟩,by simp⟩

theorem exactly (h : Opening p a q f c t) :
    Service.Correct p a f rest (.handoff q) ↔
      After (machine p a.budget a.oracle rest) (Tasks.initial a.fid q) (job p f a rest) := by
  constructor
  · rintro ⟨_,_,opened,_,_,all⟩ out path
    exact all _ (opened.runs path)
  · intro safe
    refine ⟨c,t,h,h.owners,h.issued.2.1,?_⟩
    intro x path
    have good := h.trail path
    cases x with
    | refused => exact False.elim good
    | core n z u =>
      refine ⟨by simp,by simp,⟨?_,?_⟩,by simp⟩
      · intro stuck
        cases n with
        | zero => exact False.elim (stuck _ .spent)
        | succ => exact False.elim (stuck _ .core)
      · rintro ⟨_,bad⟩
        contradiction
    | jobs out => exact safe out good

#print axioms front
#print axioms later
#print axioms shift
#print axioms continues
#print axioms exactly
end Startup
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
