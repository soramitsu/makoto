import HostTaskRecurring
import HostTaskCallbackReach
import HostCellEntryMixedBound

/-! Replay the scheduler from the actual reached handoff. The task
    check may close a branch on its invariant, but the proof obligation
    at every such invariant requires another nonempty segment. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Service
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open Tasks.Selection.Terminal.Search
open Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open HostReserve.VC (actual snapshot attach boot)
variable {input : HostReserve.VC.Input} {answers : Bounded.Responses obs}
    {o : Heap.Oracle} {rs : Machine.Tape obs}
    {req : HostBox.Request obs} {q : Node obs}
    {c : Raw.Config Raw.Window} {t : Store} {rest : Driver obs}
    {test : Raw.Full.Value → Bool} {x : Phase obs} {cut : Pool obs → Bool}

def resume (p : Schema.Program) (input : HostReserve.VC.Input) (rest : Driver obs)
    (answers : Bounded.Responses obs) (test : Raw.Full.Value → Bool)
    (cut : Pool obs → Bool) (n : Nat) : Dispatch.Rules.Continue :=
  fun z u => ∀ oracle, ∀ tape : Machine.Tape obs,
    Renew.segment (machine p input.budget oracle rest) answers test cut n
      (Tasks.initial input.fid ⟨z,attach u tape,fun _ => none⟩) = some true

theorem initial (h : Opening p (actual input o rs) q f c t)
    (ready : resume p input rest answers test cut n q.ctrl (snapshot q.data)) :
    Renew.segment (machine p input.budget o rest) answers test cut n
      (Tasks.initial input.fid q) = some true := by
  have run := ready o q.data.host.tape
  have same : (⟨q.ctrl,attach (snapshot q.data) q.data.host.tape,fun _ => none⟩ : Node obs) = q := by
    rw [← funext h.arrived.1.blank]
    rfl
  rw [same] at run
  exact run

variable [Meaning]

theorem safe (h : Opening p req q f c t)
    (cover : Exact (machine p req.budget req.oracle rest) answers)
    (again : Renew.Closed (machine p req.budget req.oracle rest) answers test cut)
    (first : Renew.segment (machine p req.budget req.oracle rest) answers test cut n
      (Tasks.initial req.fid q) = some true)
    (result : Bounded.SoundResult p f req test)
    (path : Reach p f req rest (origin req f c t) x) :
    Post p f req rest x := by
  have good := h.trail path
  cases x with
  | refused => exact False.elim good
  | core n z u =>
    refine ⟨by simp,by simp,⟨?_,by simp⟩,by simp⟩
    intro stuck
    cases n with
    | zero => exact False.elim (stuck _ .spent)
    | succ => exact False.elim (stuck _ .core)
  | jobs out =>
    have scheduled := Renew.allPrefixes cover again first good
    refine ⟨by simp,fun _ eq => Renew.faultFree scheduled (Phase.jobs.inj eq),⟨?_,?_⟩,?_⟩
    · intro stuck
      rcases scheduled.2 with ⟨v,rfl,_⟩|⟨y,go⟩
      · exact ⟨v,rfl⟩
      exact False.elim (stuck _ (.jobs go))
    · rintro ⟨v,eq⟩ y step
      cases Phase.jobs.inj eq
      cases step with
      | jobs go => cases go
    · intro v eq
      cases Phase.jobs.inj eq
      exact result _ (Renew.returns scheduled)

#print axioms initial
#print axioms safe
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Service
