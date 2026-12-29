import HostTaskPeakEntry

/-! Every scheduler order and host tape has the mixed completion
    guarantee under local safety and raw path witnesses. The entry
    tier alone gives a uniform bound on the total number of steps. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Mutex.Accept.Joined (Path prepend)
open HostReserve.VC (actual)
variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {xs : List Stmt} {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}
variable {h : Nat → Nat} {a : HostBox.Request obs} {q : Node obs} {k : Nat}
    {c : Raw.Config Raw.Window} {t : Store} {inv : Contract obs} {rest : Driver obs}
    {tags : WorkerTags} {x y : Entry.Phase obs} {input : HostReserve.VC.Input}

theorem covers (opened : Opening p a q f c t) (h : Nat → Nat) :
    allowance a.budget (h a.fid + 1) ≤
      price a.budget (fun _ => allowance a.budget (h a.fid + 1)) q := by
  have room := opened.arrived.1.time
  have pos : 1 ≤ a.budget.steps - q.ctrl.ticks := by omega
  have inc := Nat.mul_le_mul_right (allowance a.budget (h a.fid + 1) + 1) pos
  rw [Nat.one_mul] at inc
  exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans inc (Nat.le_succ _))

variable [Meaning]

theorem Follows.completion (steps : Follows p a.budget inv rest) (ok : Suitable p h)
    (goals : Constructor.AllGoals inv p a.budget rest) (opened : Opening p a q f c t)
    (safe : Scheduled p a inv rest tags f q) (reach : Reach p f a rest (origin a f c t) x)
    (src : linked p x) (room : reserve a.budget h q x ≤ n) :
    ∃ j v, j ≤ n ∧ Path (Step p f a rest) x j (.jobs (.exit v)) ∧
      ∀ store, Promises p f a.args store v := by
  induction n generalizing x with
  | zero =>
    have stuck : ∀ y, ¬ Step p f a rest x y := by
      intro y go
      have := steps.descent ok goals opened safe reach src go
      omega
    have good := opened.progress safe reach
    obtain ⟨v,rfl⟩ := good.2.2.1.mp stuck
    exact ⟨0,v,by omega,.here,good.2.2.2 v rfl⟩
  | succ n ih =>
    by_cases go : ∃ y, Step p f a rest x y
    · obtain ⟨y,moved⟩ := go
      have less := steps.descent ok goals opened safe reach src moved
      obtain ⟨j,v,le,tail,post⟩ := ih (.more reach moved) less.1 (by omega)
      exact ⟨j+1,v,by omega,prepend moved tail,post⟩
    · have good := opened.progress safe reach
      obtain ⟨v,rfl⟩ := good.2.2.1.mp (fun y step => go ⟨y,step⟩)
      exact ⟨0,v,by omega,.here,good.2.2.2 v rfl⟩

theorem Follows.fromBytes (steps : Follows p input.budget inv rest)
    (ok : checkStrata bs = some p) (checked : Goals p input f false inv rest tags) :
    (∀ y, Raw.Represents bs y ↔ y = p) ∧
    ∀ o, ∀ rs : Machine.Tape obs,
      let req := actual input o rs
      let rate := allowance input.budget (tier p input.fid + 1)
      Complete p req f rest (fun _ => rate) (read bs req) := by
  obtain ⟨dec,_,_,suitable⟩ := strataSound ok
  obtain ⟨unique,each⟩ := mixed dec checked
  refine ⟨unique,?_⟩
  intro o rs
  have safe := each o rs
  dsimp only at safe ⊢
  cases eq : read bs (actual input o rs) with
  | ordinary out =>
    rw [eq] at safe
    cases out with
    | rejected => exact Bool.false_ne_true safe.2
    | success => exact safe
  | handoff q =>
    rw [eq] at safe
    obtain ⟨c,t,opened,owners,_,tasks,post⟩ := safe
    refine ⟨c,t,opened,owners,?_⟩
    intro k y run
    obtain ⟨reach,src,le⟩ := steps.residual (a := actual input o rs) suitable checked.localSteps opened tasks run
    obtain ⟨j,v,bound,path,good⟩ := steps.completion (a := actual input o rs) suitable checked.localSteps opened tasks
      reach src (Nat.le_refl _)
    have cover := covers opened (tier p)
    have limit := Nat.le_trans le (Nat.add_le_add_left cover _)
    exact ⟨Nat.le_trans (Nat.le_add_right _ _) limit,post y reach,j,v,
      Nat.le_trans (Nat.add_le_add_left bound _) limit,path,good⟩

#print axioms covers
#print axioms Follows.completion
#print axioms Follows.fromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
