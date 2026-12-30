import HostLockBase

namespace Makoto.S1.Cooperative.Network.Registry.LockStack
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {c : Codes V} {i n : Nat}
    {h k : Cells.Store V} {xs : List Nat} {v : V}

variable {C : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {cfg : Raw.Config C} {a : Answer V} {e : Raw.Event C} {op : Op} {x : System C V}

def Grounded (x : System C V) :=
  ∀ i q, x.stack i = some q → baseLock q = false

theorem baseStart {fid : Nat} (h : Raw.beginAt cur p fid = some cfg) :
    baseLock cfg = false := by
  simp only [Raw.beginAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq,Option.pure_def] at h
  obtain ⟨_,_,_,_,rfl⟩ := h
  rfl

theorem baseStacks {out : Pool V} (ok : Grounded x) (base : baseLock e.state = false)
    (h : stacks cur p x op out e i = some cfg) : baseLock cfg = false := by
  unfold stacks at h
  split at h
  · split at h
    · contradiction
    · exact (Option.some.inj h) ▸ base
  cases op <;> try exact ok i cfg h
  simp only at h
  split at h
  · exact baseStart h
  · exact ok i cfg h

variable [DecidableEq V]

theorem baseCommit (ok : Grounded x) (base : baseLock e.state = false) :
    Grounded (commit cur p c x a op e) := by
  intro i cfg seen
  let out := transit c {x.pool with spent := e.state.ticks} a op e.status e.mark
  exact baseStacks (cur := cur) (p := p) (op := op) (out := out) ok base seen

theorem baseTick (ok : Grounded x) : Grounded (tick cur p b c x a) := by
  unfold tick
  cases x.pool.stop <;> try exact ok
  cases h : x.stack x.pool.current.id with
  | none => exact ok
  | some q =>
    have ran := baseStep cur p b (advise x.pool a (command cur p q)) {q with ticks := x.pool.spent}
    have base := ran.1.trans (ok _ q h)
    exact baseCommit (op := command cur p q) ok base

theorem baseRun (ok : Grounded x) (ys : List (Answer V)) :
    Grounded (run cur p b c x ys) := by
  induction ys generalizing x with
  | nil => exact ok
  | cons a tail ih => exact ih (baseTick ok)

theorem grounded (fid : Nat) (seed : Seed) (ys : List (Answer V)) :
    Grounded (run cur p b c (initial cur p fid seed) ys) := by
  apply baseRun
  intro i cfg h
  simp only [initial] at h
  split at h
  · exact baseStart h
  · contradiction

#print axioms baseStart
#print axioms baseStacks
#print axioms baseCommit
#print axioms baseTick
#print axioms baseRun
#print axioms grounded
end Makoto.S1.Cooperative.Network.Registry.LockStack
