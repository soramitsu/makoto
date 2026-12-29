import HostCellEntryDecisions
import TaskSelectionVerdict

/-! Count the actual control steps up to and including the transfer.
    A refused operation or spent fuel cannot create a task pool. -/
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

def measured (p : Schema.Program) (f : Func) (a : HostBox.Request obs) :
    Nat → Raw.Config Raw.Window → HostBox.Memory obs → Option (Nat × Node obs)
  | 0,_,_ => none
  | n+1,c,s =>
    match one p f a c s with
    | .refused => none
    | .switchAt r => some (1,r)
    | .more z u => (measured p f a n z u).map fun (m,r) => (m+1,r)

theorem found (ok : measured p f a n c s = some (k,q)) :
    0 < k ∧ k ≤ n ∧ seek p f a.budget a.oracle n c s = some q := by
  induction n generalizing c s k with
  | zero => contradiction
  | succ n ih =>
    rw [measured] at ok
    rw [unroll]
    cases eq : one p f a c s <;> rw [eq] at ok <;> try contradiction
    case switchAt => cases ok; exact ⟨by omega,by omega,rfl⟩
    case more =>
      obtain ⟨⟨m,r⟩,prev,eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      obtain ⟨_,le,hit⟩ := ih prev
      exact ⟨by omega,by omega,hit⟩

theorem counted (hit : seek p f a.budget a.oracle n c s = some q) :
    ∃ k, measured p f a n c s = some (k,q) := by
  induction n generalizing c s with
  | zero => contradiction
  | succ n ih =>
    rw [unroll] at hit
    rw [measured]
    cases eq : one p f a c s <;> rw [eq] at hit <;> try contradiction
    case switchAt =>
      cases Option.some.inj hit
      exact ⟨1,rfl⟩
    case more =>
      obtain ⟨k,h⟩ := ih hit
      exact ⟨k+1,by simp only [h,Option.map_some]⟩

#print axioms found
#print axioms counted
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Bounded
