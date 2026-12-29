import HostCellEntryMeasure

/-! Charge one transition for each control movement, including the
    transfer, before charging for the choices of the scheduler. -/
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

def Finishes (p : Schema.Program) (f : Func) (a : HostBox.Request obs)
    (rest : Driver obs) (test : Raw.Full.Value → Bool) : Nat → Phase obs → Prop
  | _,.refused => False
  | r,.jobs jobs => Tasks.Bound.finishes (machine p a.budget a.oracle rest)
      (fun v => test v = true) r jobs
  | 0,.core .. => False
  | _+1,.core 0 .. => False
  | r+1,.core (n+1) c s => Finishes p f a rest test r (liftHop a n (one p f a c s))

theorem cut (paid : measured p f a n c s = some (k,q)) :
    Finishes p f a rest test j (.core n c s) ↔
    k ≤ j ∧ Tasks.Bound.finishes (machine p a.budget a.oracle rest)
      (fun v => test v = true) (j-k) (Tasks.initial a.fid q) := by
  induction n generalizing c s k j with
  | zero => contradiction
  | succ n ih =>
    cases j with
    | zero => simp [Finishes,Nat.not_le.mpr (found paid).1]
    | succ j =>
      rw [measured] at paid
      rw [Finishes]
      cases eq : one p f a c s <;> rw [eq] at paid <;> try contradiction
      case switchAt =>
        cases paid
        simp [liftHop,Finishes]
      case more =>
        obtain ⟨⟨m,r⟩,prev,same⟩ := Option.map_eq_some_iff.mp paid
        cases same
        simpa only [liftHop,Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub] using
          ih (j := j) prev

theorem moved (ok : Finishes p f a rest test n x)
    (go : Step p f a rest x y) :
    0 < n ∧ Finishes p f a rest test (n-1) y := by
  cases go with
  | spent => cases n <;> contradiction
  | core =>
    cases n with
    | zero => contradiction
    | succ => exact ⟨Nat.succ_pos _,ok⟩
  | jobs move =>
    cases move with
    | schedule active act =>
      cases n with
      | zero => contradiction
      | succ => exact ⟨Nat.succ_pos _,by rw [Finishes];exact ok.2 _ (.schedule active act)⟩

#print axioms cut
#print axioms moved
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Bounded
