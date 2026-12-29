import HostTaskPeakTrace

/-! Lock scheduler continuations may depend on a private result,
    including the exact time spent in a callback. Require a raw
    path for each result produced by a valid cell and a successful
    callback. A forged result has no corresponding firing. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Raw
variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {xs : List Stmt} {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}
variable {s z : Raw.Config Window} {a : Advice} {v : Raw.Frame Window}
    {k out : Spine Window} {c : Cont Window} {root : Raw.Block} {l : Raw.Loop}
variable {h : Nat → Nat} {op : Raw.Op} {q u child : Node obs}

variable {m : Driver obs} {x : Action obs} {resume : Option Tasks.TaskId → Node obs}
    {inv : Contract obs} {rest : Driver obs} {o : Heap.Oracle} {tag : Tasks.Tag}
variable {r : Pool obs} {before after : PoolState obs}

def OnReplies (p : Schema.Program) (b : Raw.Budget) (m : Driver obs) (q : Node obs) :
    Action obs → Prop
  | .withLock _ t call => ∀ old, (∃ kind, Constructor.Valid p ⟨kind,t,old⟩) →
      ∀ answers new reply, call.body old answers (.ok (new,reply)) →
        Passage p b q.ctrl (call.resume reply).ctrl
  | act => Tracked p b m q act

theorem Tracked.replies (path : Tracked p b m q x) : OnReplies p b m q x := by
  cases x <;> try exact path
  exact fun _ _ _ _ v _ => path v

theorem OnReplies.fire (path : OnReplies p b m q x)
    (valid : r.Valid (spec inv p b) j) (ran : Tasks.Fire m r i tag x after) :
    ∃ y, Tracked p b m q y ∧ Tasks.Fire m r i tag y after := by
  cases x <;> try (refine ⟨_,?_,ran⟩; exact path)
  next lock t call =>
    cases ran with
    | @withLock _ _ _ old answers new reply found ran =>
      have cell := (valid.cells.2 _ _ found).2
      have resume := path old cell answers new reply ran
      refine ⟨.withLock lock t {call with resume := fun _ => call.resume reply},
        fun _ => resume,?_⟩
      exact .withLock (result := reply) (oracle := answers) found ran
    | @lockFault _ _ _ old answers reason found failed =>
      exact ⟨.fault reason,trivial,.fault⟩

#print axioms Tracked.replies
#print axioms OnReplies.fire
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
