import HostTaskPeakPool

/-! The ordinary prefix can only consume machine rank. At the switch,
    every job still has its own source provenance. Fold that invariant
    through all scheduler transitions together with the remaining cost. -/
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

theorem prefixMeasure {S V E : Type} {m : Raw.Full.Engine S V E} {u v : S}
    {z : Raw.Config Raw.Window} (path : Live Raw.machine m p f b n c u z v)
    (src : Sourced p c) (ok : Suitable p h) : measure h b z ≤ measure h b c := by
  induction path with
  | here => exact Nat.le_refl _
  | @more n c u s t d go _ ih =>
    have run := go.2.2.1
    have one : Passage p b c (Raw.step Raw.machine p b d.advice c).state :=
      .one (by rw [run]; rfl)
    exact Nat.le_trans (ih src.step) (Nat.le_of_lt (one.spend ok src))

theorem entryLimit (opened : Opening p a q f c t) (ok : Suitable p h) :
    purse h a.budget q ≤ allowance a.budget (h a.fid + 1) := by
  obtain ⟨_,_,_,path⟩ := opened.arrived
  rw [← initialMeasure opened.initial h]
  exact prefixMeasure path (Sourced.begin opened.initial) ok

def linked (p : Schema.Program) : Entry.Phase obs → Prop
  | .jobs out => lineage p out
  | _ => True

def reserve (b : Raw.Budget) (h : Nat → Nat) (q : Node obs) : Entry.Phase obs → Nat
  | .core n .. => n + purse h b q
  | .jobs out => Tasks.Bound.remaining (purse h b) out
  | .refused => 0

variable [Meaning]

theorem Follows.descent (steps : Follows p a.budget inv rest) (ok : Suitable p h)
    (goals : Constructor.AllGoals inv p a.budget rest) (opened : Opening p a q f c t)
    (safe : Scheduled p a inv rest tags f q) (reach : Reach p f a rest (origin a f c t) x)
    (src : linked p x) (go : Step p f a rest x y) :
    linked p y ∧ reserve a.budget h q y < reserve a.budget h q x := by
  have track := opened.trail reach
  cases go with
  | spent => exact absurd track.1 (by simp [seek])
  | jobs move => exact steps.fire goals ok (safe _ track).1 src move
  | @core n z u =>
    have hit := track.1
    rw [unroll] at hit
    cases hop : one p f a z u with
    | refused => rw [hop] at hit; contradiction
    | more => simp only [liftHop,reserve,linked,true_and]; omega
    | switchAt r =>
      rw [hop] at hit
      have same : r = q := Option.some.inj hit
      simp only [liftHop,same,reserve,linked,Tasks.Bound.initialCost]
      exact ⟨lineageStart (Sourced.entry (open_iff.mpr ⟨_,_,_,opened⟩)) _, by omega⟩

theorem Follows.residual (steps : Follows p a.budget inv rest) (ok : Suitable p h)
    (goals : Constructor.AllGoals inv p a.budget rest) (opened : Opening p a q f c t)
    (safe : Scheduled p a inv rest tags f q)
    (path : Path (Step p f a rest) (origin a f c t) k y) :
    Reach p f a rest (origin a f c t) y ∧ linked p y ∧
      k + reserve a.budget h q y ≤ a.fuel + allowance a.budget (h a.fid + 1) := by
  induction path with
  | here =>
    have le := entryLimit opened ok
    exact ⟨.refl,trivial,by simp only [origin,reserve]; omega⟩
  | more _ go ih =>
    have lt := steps.descent ok goals opened safe ih.1 ih.2.1 go
    exact ⟨.more ih.1 go,lt.1,by omega⟩

#print axioms prefixMeasure
#print axioms entryLimit
#print axioms Follows.descent
#print axioms Follows.residual
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
