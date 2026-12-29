import HostCellEntryRoute

/-! The combined system starts in the ordinary machine. Its first
    task pool contains exactly the node reached by that execution.
    All later transitions use the existing scheduler. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

variable {u : HostBox.Memory obs} {z : Raw.Config Raw.Window} {rest : Driver obs}

inductive Phase (obs : Machine.Obs) where
  | core (fuel : Nat) (c : Raw.Config Raw.Window) (s : HostBox.Memory obs)
  | jobs (out : PoolState obs)
  | refused

def liftHop (a : HostBox.Request obs) (n : Nat) : Hop obs → Phase obs
  | .more z u => .core n z u
  | .switchAt q => .jobs (Tasks.initial a.fid q)
  | .refused => .refused

inductive Step (p : Schema.Program) (f : Func) (a : HostBox.Request obs) (rest : Driver obs) :
    Phase obs → Phase obs → Prop where
  | spent {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} : Step p f a rest (.core 0 c s) .refused
  | core {n : Nat} {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} : Step p f a rest (.core (n+1) c s) (liftHop a n (one p f a c s))
  | jobs {x y : _} (go : Tasks.Step (machine p a.budget a.oracle rest) x y) :
      Step p f a rest (.jobs x) (.jobs y)

inductive Reach (p : Schema.Program) (f : Func) (a : HostBox.Request obs) (rest : Driver obs)
    (start : Phase obs) : Phase obs → Prop where
  | refl : Reach p f a rest start start
  | more {x y : _} (prior : Reach p f a rest start x) (go : Step p f a rest x y) :
      Reach p f a rest start y

variable {x y w : Phase obs} {out : PoolState obs}

theorem Reach.follow (first : Reach p f a rest x y) (next : Reach p f a rest y w) :
    Reach p f a rest x w := by
  induction next with
  | refl => exact first
  | more _ go ih => exact .more ih go

theorem reaches (ok : seek p f a.budget a.oracle n c s = some q) :
    Reach p f a rest (.core n c s) (.jobs (Tasks.initial a.fid q)) := by
  induction n generalizing c s with
  | zero => contradiction
  | succ n ih =>
    have here : Reach p f a rest (.core (n+1) c s) (liftHop a n (one p f a c s)) :=
      .more .refl .core
    rw [unroll] at ok
    cases h : one p f a c s with
    | refused => rw [h] at ok; contradiction
    | switchAt r =>
      rw [h] at ok here
      have e : r = q := Option.some.inj ok
      cases e
      exact here
    | more z u =>
      rw [h] at ok here
      exact here.follow (ih ok)

def origin (a : HostBox.Request obs) (f : Func) (c : Raw.Config Raw.Window) (t : Store) :=
  Phase.core a.fuel c (HostBox.start a f t)

theorem Opening.runs (h : Opening p a q f c t)
    (path : Tasks.Reachable (machine p a.budget a.oracle rest) (Tasks.initial a.fid q) out) :
    Reach p f a rest (origin a f c t) (.jobs out) := by
  induction path with
  | refl => exact reaches (exactSearch.mpr h.arrived)
  | step _ go ih => exact .more ih (.jobs go)

#print axioms reaches
#print axioms Opening.runs

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
