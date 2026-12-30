import HostPayloadCriterion
import HostCellEntryBounded

/-! Bind the changing ownership table to the exact pool reached
    from the decoded Core entry. The projection policy and starting
    heap are supplied. The task machine and allocation oracle are
    the ones from the original request. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Bounded.Settlement
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule
open Tasks.Selection.Terminal.Search
open Mutex.Accept.Joined (Path)
open Raw.Full.SharedHeap.Schedule.Lifetime
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {obs : Machine.Obs}
    {a : HostBox.Request obs} {n : Nat} {bs : List UInt8}
    {rest : Driver obs} {test : Raw.Full.Value → Bool}
    {answers : Responses obs} {heap : SharedHeap.State}
    {policy : Sweep.Policy (Node obs) Raw.Full.Value}

def check (bs : List UInt8) (a : HostBox.Request obs) (rest : Driver obs)
    (answers : Responses obs)
    (policy : Sweep.Policy (Node obs) Raw.Full.Value)
    (heap : SharedHeap.State) (test : Raw.Full.Value → Bool) (n : Nat) := do
  let p ← EchoLock.decode bs
  guard (decide (0 < a.budget.depth))
  let f ← p.fns[a.fid]?
  let c ← Raw.beginAt Raw.machine p a.fid
  let t ← Calls.prepare p f a.args
  let (k,q) ← measured p f a a.fuel c (HostBox.start a f t)
  return decide (k ≤ n) && Sweep.check
    (machine p a.budget a.oracle rest) answers policy a.oracle test (n-k) (Tasks.initial a.fid q) heap

theorem unpack (dec : Raw.decodeAll bs = some p)
    (ran : check bs a rest answers policy heap test n = some true) :
    ∃ f c t q k, Opening p a q f c t ∧
      measured p f a a.fuel c (HostBox.start a f t) = some (k,q) ∧ k ≤ n ∧
      Sweep.check (machine p a.budget a.oracle rest)
        answers policy a.oracle test (n-k) (Tasks.initial a.fid q) heap = true := by
  simp only [check,EchoLock.decodeExact,dec,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Calls.guarded,
    Bool.and_eq_true,decide_eq_true_eq] at ran
  obtain ⟨_,depth,g,slot,z,first,u,init,⟨j,r⟩,hit,le,accepted⟩ := ran
  exact ⟨g,z,u,r,j,⟨depth,slot,first,init,exactSearch.mp (found hit).2.2⟩,hit,le,accepted⟩

variable [Meaning]

structure AllGoals (bs : List UInt8) (p : Schema.Program) (a : HostBox.Request obs)
    (rest : Driver obs) (answers : Responses obs)
    (policy : Sweep.Policy (Node obs) Raw.Full.Value)
    (heap : SharedHeap.State) (test : Raw.Full.Value → Bool) (n : Nat) : Prop where
  entry : ∃ f, p.fns[a.fid]? = some f ∧ Static.Admissible p f a.args ∧ Requires p f a.args ∧
    SoundResult p f a test
  coverage : Exact (machine p a.budget a.oracle rest) answers
  good : SharedHeap.Good heap
  accepted : check bs a rest answers policy heap test n = some true

def Correct (p : Schema.Program) (a : HostBox.Request obs) (rest : Driver obs)
    (policy : Sweep.Policy (Node obs) Raw.Full.Value)
    (heap : SharedHeap.State) (test : Raw.Full.Value → Bool) (n : Nat) :=
  Entry.Bounded.Correct p a rest n ∧
  ∃ f c t q k, Opening p a q f c t ∧
    measured p f a a.fuel c (HostBox.start a f t) = some (k,q) ∧ k ≤ n ∧
    Sweep.Safe (machine p a.budget a.oracle rest)
      policy a.oracle test (n-k) a.fid q heap

theorem correct (dec : Raw.decodeAll bs = some p)
    (goals : AllGoals bs p a rest answers policy heap test n) :
    (∀ u, Raw.Represents bs u ↔ u = p) ∧ Correct p a rest policy heap test n := by
  obtain ⟨⟨g,idx,args,pre,post⟩,cover,good,yes⟩ := goals
  obtain ⟨f,c,t,q,k,h,measuredAt,le,audit⟩ := unpack dec yes
  cases Option.some.inj (idx.symm.trans h.function)
  have safe := Sweep.sound cover good audit
  have done : Finishes p g a rest test n (origin a g c t) := by
    rw [origin,cut measuredAt]
    exact ⟨le,safe.ends⟩
  exact ⟨Raw.uniqueAt dec,⟨_,c,t,q,h,args,pre,h.owners,h.issued.2.1,
    fun _ _ path => paths done post path⟩,_,c,t,q,k,h,measuredAt,le,safe⟩

#print axioms unpack
#print axioms correct
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Bounded.Settlement
