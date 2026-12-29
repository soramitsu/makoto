import HostCellEntryOwners

/-! One ordinary transition or the first synchronization request.
    A missing constructor, stale fuel and unexpected failures remain
    observable. Reaching the scheduler takes a separate transition. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

variable {u : HostBox.Memory obs} {z : Raw.Config Raw.Window} {rest : Driver obs}

inductive Hop (obs : Machine.Obs) where
  | more (c : Raw.Config Raw.Window) (s : HostBox.Memory obs)
  | switchAt (q : Node obs)
  | refused

def one (p : Schema.Program) (f : Func) (a : HostBox.Request obs)
    (c : Raw.Config Raw.Window) (s : HostBox.Memory obs) : Hop obs :=
  if c.ticks < a.budget.steps then
    match effectAt Raw.machine (engine obs a.oracle) p f s c.live.stack with
    | .error .invalid =>
      match boundary p a.budget c s with
      | some q => .switchAt q
      | none => .refused
    | .ok d =>
      let e := Raw.step Raw.machine p a.budget d.advice c
      if (engine obs a.oracle).shape p f d.data && decide (e.status = .running) && d.result.isNone
      then .more e.state d.data else .refused
    | .error _ => .refused
  else .refused

def resume (p : Schema.Program) (f : Func) (a : HostBox.Request obs) (n : Nat) :
    Hop obs → Option (Node obs)
  | .more z u => seek p f a.budget a.oracle n z u
  | .switchAt q => some q
  | .refused => none

theorem unroll :
    seek p f a.budget a.oracle (n+1) c s = resume p f a n (one p f a c s) := by
  by_cases time : c.ticks < a.budget.steps
  · rw [seek,one,if_pos time]
    simp [guard,time]
    cases effectAt Raw.machine (engine obs a.oracle) p f s c.live.stack with
    | error why =>
      cases why <;> try rfl
      cases boundary p a.budget c s <;> rfl
    | ok d =>
      dsimp only
      split <;> simp_all [resume]
  · rw [seek,one,if_neg time]
    simp [guard,time,resume]

theorem moved (h : one p f a c s = .more z u) :
    ∃ d, Go Raw.machine (engine obs a.oracle) p f a.budget c s d ∧
      z = (Raw.step Raw.machine p a.budget d.advice c).state ∧ u = d.data := by
  unfold one at h
  split at h <;> try contradiction
  split at h
  · split at h <;> contradiction
  · rename_i d effect
    dsimp only at h
    split at h <;> try contradiction
    rename_i guardOk
    simp only [Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none] at guardOk
    cases h
    exact ⟨d,⟨effect,guardOk.1.1,guardOk.1.2,guardOk.2⟩,rfl,rfl⟩
  · contradiction

theorem appendLive {m : Nat}
    (first : Live Raw.machine (engine obs a.oracle) p f a.budget k c s z u)
    {y : Raw.Config Raw.Window} {v : HostBox.Memory obs}
    (later : Live Raw.machine (engine obs a.oracle) p f a.budget m z u y v) :
    Live Raw.machine (engine obs a.oracle) p f a.budget (k+m) c s y v := by
  induction first with
  | here => simpa using later
  | more go _ ih => rw [Nat.succ_add]; exact .more go (ih later)

#print axioms unroll
#print axioms moved
#print axioms appendLive

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
