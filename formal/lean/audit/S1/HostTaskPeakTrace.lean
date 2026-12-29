import HostTaskPeakCost

/-! Evidence for a scheduler action uses raw paths. For a launch
    the shared prefix reaches the actual spawn instruction. All
    resumed paths leave that point and the child starts at the
    recorded target, even with denied launches in the same rule. -/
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

structure Fork (p : Schema.Program) (b : Raw.Budget) (q child : Node obs)
    (resume : Option Tasks.TaskId → Node obs) (s : Raw.Config Window) : Prop where
  prior : q.ctrl = s ∨ Passage p b q.ctrl s
  site : ∃ w k dst j args pos span next, s.live.stack = .block w :: k ∧
    Raw.machine.fetch w = some (⟨.Spawn dst j args,pos,span⟩,next) ∧
    Raw.beginAt Raw.machine p j = some child.ctrl
  parent : ∀ id, Passage p b s (resume id).ctrl

theorem Fork.first (made : Fork p b q child resume s) (src : Sourced p q.ctrl) :
    Sourced p s := by
  rcases made.prior with rfl|path
  · exact src
  exact path.source src

theorem Fork.childSource (made : Fork p b q child resume s) : Sourced p child.ctrl := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,starts⟩ := made.site
  exact Sourced.begin starts

theorem Fork.follows (made : Fork p b q child resume s) (id : Option Tasks.TaskId) :
    Passage p b q.ctrl (resume id).ctrl := by
  rcases made.prior with rfl|path
  · exact made.parent id
  exact .join path (made.parent id)

theorem Fork.funded (made : Fork p b q child resume s)
    (ok : Suitable p h) (src : Sourced p q.ctrl) (id : Tasks.TaskId) :
    purse h b (resume (some id)) + purse h b child < purse h b q := by
  obtain ⟨w,k,dst,j,args,pos,span,next,stack,read,starts⟩ := made.site
  have payChild : purse h b child ≤ allowance b (peak h q.ctrl) := by
    obtain ⟨f,found,hit⟩ := (made.first src).link (edge := ⟨.spawn,pos,j⟩)
      stack read (by simp [atSite])
    have le : h j < peak h s :=
      Nat.lt_of_lt_of_le (ok.grant found hit) (Nat.le_max_left _ _)
    have top : peak h s ≤ peak h q.ctrl := by
      rcases made.prior with rfl|path
      · exact Nat.le_refl _
      exact path.peak ok src
    rw [purse,initialMeasure starts]
    exact mono _ (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le le top))
  have path := made.follows (some id)
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left payChild _)
    (payable path.rank (path.peak ok src))

def Tracked (p : Schema.Program) (b : Raw.Budget) (m : Driver obs) (q : Node obs) :
    Action obs → Prop
  | .next v => Passage p b q.ctrl v.ctrl
  | .host ok k => ∀ v, ok v → Passage p b q.ctrl (k v).ctrl
  | .fault _ | .ret _ => True
  | .spawn _ w k => ∃ s, Fork p b q w k s
  | .join _ _ k | .intoInner _ _ _ k => ∀ v, Passage p b q.ctrl (k v).ctrl
  | .newCell _ k => ∀ id, Passage p b q.ctrl (k id).ctrl
  | .withLock _ _ call => ∀ v, Passage p b q.ctrl (call.resume v).ctrl
  | .atomic _ t op => ∀ v, Passage p b q.ctrl (op.commit (m.wrap t) v).1.ctrl

theorem Tracked.spends (path : Tracked p b m q x) (ok : Suitable p h)
    (src : Sourced p q.ctrl) : Tasks.Bound.spends m (purse h b) q x := by
  cases x <;> simp only [Tracked,Tasks.Bound.spends] at path ⊢
  · exact path.spend ok src
  · exact fun v h => (path v h).spend ok src
  · obtain ⟨s,made⟩ := path
    exact ⟨(made.follows none).spend ok src,made.funded ok src⟩
  all_goals exact fun v => (path v).spend ok src

#print axioms Fork.first
#print axioms Fork.childSource
#print axioms Fork.follows
#print axioms Fork.funded
#print axioms Tracked.spends
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
