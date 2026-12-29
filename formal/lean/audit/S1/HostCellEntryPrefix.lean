import HostCellEntryInterval

/-! Every prefix retains the residual budget. A nonfinal state has an
    actual transition. A pool with only blocked tasks cannot pass. -/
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

theorem remaining (ok : Finishes p f a rest test n x)
    (path : Path (Step p f a rest) x k y) :
    k ≤ n ∧ Finishes p f a rest test (n-k) y := by
  induction path with
  | here => exact ⟨Nat.zero_le _,ok⟩
  | more _ go ih =>
    obtain ⟨pos,h⟩ := moved ih.2 go
    exact ⟨by omega,h⟩

theorem progress (ok : Finishes p f a rest test n x) :
    (∃ v, x = .jobs (.exit v) ∧ test v = true) ∨
    (∃ y, Step p f a rest x y) := by
  cases x with
  | refused => simp [Finishes] at ok
  | core k c s =>
    right
    cases k with
    | zero => cases n <;> contradiction
    | succ => exact ⟨_,.core⟩
  | jobs out =>
    rw [Finishes] at ok
    cases out with
    | fault => simp [Tasks.Bound.finishes] at ok
    | exit v => exact Or.inl ⟨v,rfl,by simpa only [Tasks.Bound.finishes] using ok⟩
    | running r =>
      cases n with
      | zero => contradiction
      | succ =>
        obtain ⟨y,go⟩ := ok.1
        exact Or.inr ⟨_,.jobs go⟩

theorem completes (ok : Finishes p f a rest test n x) :
    ∃ j v, j ≤ n ∧ Path (Step p f a rest) x j (.jobs (.exit v)) ∧ test v = true := by
  induction n generalizing x with
  | zero =>
    rcases progress ok with ⟨v,rfl,h⟩ | ⟨y,go⟩
    · exact ⟨0,v,Nat.le_refl _,.here,h⟩
    · exact False.elim (Nat.lt_irrefl _ (moved ok go).1)
  | succ n ih =>
    rcases progress ok with ⟨v,rfl,h⟩ | ⟨y,go⟩
    · exact ⟨0,v,Nat.zero_le _,.here,h⟩
    · obtain ⟨j,v,le,path,h⟩ := ih (moved ok go).2
      exact ⟨j+1,v,Nat.succ_le_succ le,prepend go path,h⟩

#print axioms remaining
#print axioms progress
#print axioms completes
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Bounded
