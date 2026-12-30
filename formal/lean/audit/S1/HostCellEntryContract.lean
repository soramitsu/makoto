import HostCellEntryJudgment

/-! Relate the accepting Boolean to the declared postcondition at
    every possible exit. A stopped pool must be a successful exit. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Bounded
open Schema Raw.Full Raw.Full.Goal
open Tasks.Selection.Terminal.Search
open Mutex.Accept.Joined (Path prepend)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs}
    {a : HostBox.Request obs} {q : Node obs} {n k j : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}
    {rest : Driver obs} {test : Raw.Full.Value → Bool} {x y : Phase obs}
    {out : PoolState obs}

variable [Meaning]
variable {answers : Responses obs}

def SoundResult (p : Schema.Program) (f : Func) (a : HostBox.Request obs)
    (test : Raw.Full.Value → Bool) : Prop :=
  ∀ v, test v = true → ∀ store, Promises p f a.args store v

theorem valid (ok : Finishes p f a rest test n x) (exit : SoundResult p f a test) :
    Post p f a rest x := by
  refine ⟨?_,?_,⟨?_,?_⟩,?_⟩
  · rintro rfl
    simp [Finishes] at ok
  · rintro why rfl
    simp [Finishes,Tasks.Bound.finishes] at ok
  · intro stuck
    rcases progress ok with ⟨v,eq,_⟩ | ⟨y,go⟩
    · exact ⟨v,eq⟩
    · exact absurd go (stuck y)
  · rintro ⟨v,rfl⟩ y go
    cases go with
    | jobs move => cases move
  · rintro v rfl
    exact exit v (by simpa only [Finishes,Tasks.Bound.finishes] using ok)

theorem paths (ok : Finishes p f a rest test n x) (exit : SoundResult p f a test)
    (path : Path (Step p f a rest) x k y) :
    k ≤ n ∧ Post p f a rest y ∧
      ∃ j v, k+j ≤ n ∧ Path (Step p f a rest) y j (.jobs (.exit v)) ∧
        ∀ store, Promises p f a.args store v := by
  obtain ⟨le,still⟩ := remaining ok path
  obtain ⟨m,v,room,run,good⟩ := completes still
  exact ⟨le,valid still exit,m,v,by omega,run,exit v good⟩

#print axioms valid
#print axioms paths
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Bounded
