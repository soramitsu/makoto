import HostCellEntryContract

/-! A bounded rule for calls that create a task pool. The decoded
    entry, ordinary prelude, handoff and all task transitions share
    one bound. Oracles, the remaining driver and the test are explicit. -/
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

variable [Meaning] {answers : Responses obs}

structure AllGoals (bs : List UInt8) (p : Schema.Program) (a : HostBox.Request obs)
    (rest : Driver obs) (answers : Responses obs) (test : Raw.Full.Value → Bool) (n : Nat) :
    Prop where
  entry : ∃ f, p.fns[a.fid]? = some f ∧ Static.Admissible p f a.args ∧ Requires p f a.args ∧
    SoundResult p f a test
  coverage : Exact (machine p a.budget a.oracle rest) answers
  accepted : check bs a rest answers test n = some true

def Correct (p : Schema.Program) (a : HostBox.Request obs) (rest : Driver obs) (n : Nat) :=
  ∃ f c t q, Opening p a q f c t ∧ Static.Admissible p f a.args ∧ Requires p f a.args ∧
    Inventory a f t q.data ∧ 0 < q.data.stock.length ∧
    ∀ k y, Path (Step p f a rest) (origin a f c t) k y →
      k ≤ n ∧ Post p f a rest y ∧
      ∃ j v, k+j ≤ n ∧ Path (Step p f a rest) y j (.jobs (.exit v)) ∧
        ∀ store, Promises p f a.args store v

theorem correct (dec : Raw.decodeAll bs = some p)
    (goals : AllGoals bs p a rest answers test n) :
    (∀ u, Raw.Represents bs u ↔ u = p) ∧ Correct p a rest n := by
  obtain ⟨⟨g,idx,args,pre,post⟩,cover,yes⟩ := goals
  obtain ⟨f,c,t,q,h,iff⟩ := decision dec cover yes
  cases Option.some.inj (idx.symm.trans h.function)
  exact ⟨Raw.uniqueAt dec,_,c,t,q,h,args,pre,h.owners,h.issued.2.1,
    fun _ _ path => paths (iff.mp rfl) post path⟩

#print axioms correct
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Bounded
