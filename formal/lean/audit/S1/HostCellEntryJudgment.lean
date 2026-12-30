import HostCellEntryPrefix

/-! Check a single allowance for the complete run from decoded
    entry. No caller-supplied store or task state is accepted. -/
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

abbrev Responses (obs : Machine.Obs) := Answers (Node obs) Raw.Full.Value Raw.Full.Fault

variable {answers : Responses obs} {flag : Bool}

def examine (p : Schema.Program) (f : Func) (a : HostBox.Request obs)
    (rest : Driver obs) (answers : Responses obs) (test : Raw.Full.Value → Bool)
    (c : Raw.Config Raw.Window) (t : Store) (n : Nat) := do
  let (k,q) ← measured p f a a.fuel c (HostBox.start a f t)
  if k ≤ n then
    judge (machine p a.budget a.oracle rest) answers test (n-k) (Tasks.initial a.fid q)
  else return false

theorem inspected (exact : Exact (machine p a.budget a.oracle rest) answers)
    (ran : examine p f a rest answers test c t n = some flag) :
    (∃ q, seek p f a.budget a.oracle a.fuel c (HostBox.start a f t) = some q) ∧
    (flag = true ↔ Finishes p f a rest test n (origin a f c t)) := by
  simp only [examine,Option.bind_eq_bind,Option.bind_eq_some_iff] at ran
  obtain ⟨⟨k,r⟩,got,h⟩ := ran
  refine ⟨⟨r,(found got).2.2⟩,?_⟩
  rw [origin,cut got]
  split at h
  · rename_i le
    rw [and_iff_right le]
    exact Tasks.Selection.Terminal.Search.correct exact h
  · rename_i short
    cases h
    simp [short]

def check (bs : List UInt8) (a : HostBox.Request obs) (rest : Driver obs)
    (answers : Responses obs) (test : Raw.Full.Value → Bool) (n : Nat) := do
  let p ← EchoLock.decode bs
  guard (decide (0 < a.budget.depth))
  let f ← p.fns[a.fid]?
  let c ← Raw.beginAt Raw.machine p a.fid
  let t ← Calls.prepare p f a.args
  examine p f a rest answers test c t n

theorem decision (dec : Raw.decodeAll bs = some p)
    (exact : Exact (machine p a.budget a.oracle rest) answers)
    (ran : check bs a rest answers test n = some flag) :
    ∃ f c t q, Opening p a q f c t ∧
      (flag = true ↔ Finishes p f a rest test n (origin a f c t)) := by
  simp only [check,EchoLock.decodeExact,dec,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Calls.guarded,decide_eq_true_eq] at ran
  obtain ⟨_,depth,g,slot,z,first,u,init,h⟩ := ran
  obtain ⟨⟨r,hit⟩,iff⟩ := inspected exact h
  exact ⟨g,z,u,r,⟨depth,slot,first,init,exactSearch.mp hit⟩,iff⟩

#print axioms inspected
#print axioms decision
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Bounded
