import HostTaskService

/-! One contract for synchronous returns and constructor transfers.
    Every admitted function must preserve the source postcondition.
    Only a declaration allowing divergence may omit a completion bound. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.ContractMode
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC (actual)
open Mutex.Accept.Joined (Path)
variable [Meaning] {input : HostReserve.VC.Input} {req : HostBox.Request obs}
    {rest : Driver obs} {rates : Nat → Nat} {out : Dispatch.Result obs}

omit [Meaning] in
theorem counted {x y : Phase obs} (path : Reach p f req rest x y) :
    ∃ k, Path (Step p f req rest) x k y := by
  induction path with
  | refl => exact ⟨0,.here⟩
  | more _ go ih =>
    obtain ⟨k,pre⟩ := ih
    exact ⟨k+1,.more pre go⟩

theorem preserves (done : Complete p req f rest rates out) :
    Service.Correct p req f rest out := by
  cases out with
  | ordinary ans => cases ans <;> exact done
  | handoff q =>
    obtain ⟨c,t,h,inv,paths⟩ := done
    refine ⟨c,t,h,inv,h.issued.2.1,?_⟩
    intro x path
    obtain ⟨k,pre⟩ := counted path
    exact (paths k x pre).2.1

def AllGoals (p : Schema.Program) (input : HostReserve.VC.Input) (f : Func) (rest : Driver obs) : Prop :=
  if f.mayDiverge then
    ∃ answers test cut n, Service.AllGoals p input f rest answers test cut n
  else
    stratified p = true ∧ ∃ inv tags,
      Goals p input f false inv rest tags ∧ Follows p input.budget inv rest

def Correct (p : Schema.Program) (input : HostReserve.VC.Input) (f : Func)
    (rest : Driver obs) (bs : List UInt8) : Prop :=
  p.fns[input.fid]? = some f ∧ Static.Admissible p f input.args ∧ Requires p f input.args ∧
    ∀ o, ∀ tape : Machine.Tape obs,
      let a := actual input o tape
      let result := Dispatch.read bs a
      Service.Correct p a f rest result ∧
        (f.mayDiverge = false → ∃ rates, Complete p a f rest rates result)

theorem entry (dec : Raw.decodeAll bs = some p)
    (goals : AllGoals p input f rest) : Correct p input f rest bs := by
  unfold AllGoals at goals
  split at goals
  next mode =>
    obtain ⟨_,_,_,_,checked⟩ := goals
    obtain ⟨slot,_,args,pre,done⟩ := Service.allInputs dec checked
    exact ⟨slot,args,pre,fun o tape => ⟨done o tape,fun no => Bool.false_ne_true (no.symm.trans mode) |>.elim⟩⟩
  next =>
    obtain ⟨graph,_,_,checked,steps⟩ := goals
    have read : checkStrata bs = some p := by simp [checkStrata,EchoLock.decodeExact,dec,graph,guard]
    have done := (Follows.fromBytes (p := p) (input := input) (rest := rest)
      (f := f) steps read checked).2
    obtain ⟨_,_,init,_⟩ := checked.booted
    refine ⟨init.slot,checked.requires.1,checked.requires.2,?_⟩
    intro o tape
    have total := done o tape
    let rates := fun _ : Nat => allowance input.budget (tier p input.fid + 1)
    exact ⟨preserves (rates := rates) (req := actual input o tape) (rest := rest)
      (out := Dispatch.read bs (actual input o tape)) total,fun _ => ⟨rates,total⟩⟩

#print axioms counted
#print axioms preserves
#print axioms entry
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.ContractMode
