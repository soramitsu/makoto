import HostPayloadEntry

/-! Keep the existing statement about every prefix of the mixed
    execution. Additionally bind slot reclamation to the very same
    function, prelude and task machine reached from Core bytes.
    The handle interpretation and starting heap are parameters. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Bounded.Reclaim
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule
open Tasks.Selection.Terminal.Search
open Mutex.Accept.Joined (Path)
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs}
    {a : HostBox.Request obs} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {bs : List UInt8} {t : Store}
    {rest : Driver obs} {test : Raw.Full.Value → Bool}
    {answers : Responses obs} {out : PoolState obs}
    {view : SharedHeap.Schedule.View (Node obs) Raw.Full.Value} {read : Tasks.Cell Raw.Full.Value → List Nat}
    {refs : List Nat} {heap : SharedHeap.State}

variable [Meaning]

structure AllGoals (bs : List UInt8) (p : Schema.Program) (a : HostBox.Request obs)
    (rest : Driver obs) (answers : Responses obs) (view : SharedHeap.Schedule.View (Node obs) Raw.Full.Value)
    (read : Tasks.Cell Raw.Full.Value → List Nat) (heap : SharedHeap.State)
    (test : Raw.Full.Value → Bool) (n : Nat) : Prop where
  entry : ∃ f, p.fns[a.fid]? = some f ∧ Static.Admissible p f a.args ∧ Requires p f a.args ∧
    SoundResult p f a test
  coverage : Exact (machine p a.budget a.oracle rest) answers
  good : SharedHeap.Good heap
  accepted : check bs a rest answers view read heap.refs test n = some true

def Correct (p : Schema.Program) (a : HostBox.Request obs) (rest : Driver obs)
    (view : SharedHeap.Schedule.View (Node obs) Raw.Full.Value)
    (read : Tasks.Cell Raw.Full.Value → List Nat) (heap : SharedHeap.State) (n : Nat) :=
  Entry.Bounded.Correct p a rest n ∧
  ∃ f c t q, Opening p a q f c t ∧
    ∀ r, Reach p f a rest (origin a f c t) (.jobs (.running r)) →
      Payload.Holds view read heap r ∧
      ∀ v, Tasks.Step (machine p a.budget a.oracle rest) (.running r) (.exit v) →
        Payload.Inventory.Empty r ∧ heap.refs.Perm (view.result v) ∧
          ∀ store, Promises p f a.args store v

theorem correct (dec : Raw.decodeAll bs = some p)
    (goals : AllGoals bs p a rest answers view read heap test n) :
    (∀ u, Raw.Represents bs u ↔ u = p) ∧ Correct p a rest view read heap n := by
  obtain ⟨⟨g,idx,args,pre,post⟩,cover,good,yes⟩ := goals
  obtain ⟨f,c,t,q,k,h,measuredAt,le,audit⟩ := unpack dec yes
  cases Option.some.inj (idx.symm.trans h.function)
  have done : Finishes p g a rest test n (origin a g c t) := by
    rw [origin,cut measuredAt]
    exact ⟨le,forget (Payload.Inventory.finishes cover
      (Tasks.Selection.Terminal.Search.start _ _) audit)⟩
  refine ⟨Raw.uniqueAt dec,⟨_,c,t,q,h,args,pre,h.owners,h.issued.2.1,
    fun _ _ path => paths done post path⟩,_,c,t,q,h,?_⟩
  intro r reached
  have prior := h.exactTasks.mp reached
  refine ⟨Payload.Inventory.stable cover good audit prior,?_⟩
  intro v step
  obtain ⟨quiet,ok,held⟩ := Payload.Inventory.released cover audit prior step
  exact ⟨quiet,held,post v ok⟩

#print axioms correct
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Bounded.Reclaim
