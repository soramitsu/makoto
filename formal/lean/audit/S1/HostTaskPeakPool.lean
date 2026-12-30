import HostTaskReplies

/-! Keep the origin of every live task under arbitrary scheduler
    interleaving. This invariant follows from the initial cursor
    and the task transitions. It need not be an extra local contract. -/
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

def originOf (p : Schema.Program) {obs : Machine.Obs} (_ : Nat) :
    Tasks.Thread (Node obs) Raw.Full.Value → Prop
  | .live _ q => Sourced p q.ctrl
  | .done .. => True

def lineage (p : Schema.Program) : PoolState obs → Prop
  | .running r => r.tasks.Valid (originOf p)
  | .exit _ | .fault _ => True

theorem lineageStart (src : Sourced p q.ctrl) (tag : Tasks.Tag) :
    lineage p (Tasks.initial tag q) := (Tasks.Table.valid_empty _).push src

theorem Tracked.lineage (path : Tracked p b m q x) (prior : Levels.lineage p (.running r))
    (active : r.tasks.read i = some (.live tag q))
    (ran : Tasks.Fire m r i tag x after) : Levels.lineage p after := by
  change r.tasks.Valid (originOf p) at prior
  have src : Sourced p q.ctrl := (prior.2 _ _ active).2
  have keep : ∀ u : Node obs, Passage p b q.ctrl u.ctrl →
      (r.resume i tag u).tasks.Valid (originOf p) := fun _ moved =>
    prior.replace active (moved.source src)
  cases ran <;> simp only [Levels.lineage,Tracked] at path ⊢
  case next => exact keep _ path
  case host ok => exact keep _ (path _ ok)
  case finish => exact prior.replace active trivial
  case spawnNo =>
    obtain ⟨_,made⟩ := path
    exact keep _ (made.follows none)
  case spawnYes =>
    obtain ⟨_,made⟩ := path
    exact (keep _ (made.follows (some r.tasks.next))).push made.childSource
  case join => exact (keep _ (path _)).erase _
  case newCell => exact keep _ (path _)
  case intoInner => exact keep _ (path _)
  case withLock => exact keep _ (path _)
  case atomic => exact keep _ (path _)
  all_goals trivial

def Follows (p : Schema.Program) (b : Raw.Budget) (inv : Contract obs) (rest : Driver obs) :=
  ∀ tag q, Separate q → inv.frame tag q → Sourced p q.ctrl → make p b q = none →
    wrapper p b q = none → ∀ o, OnReplies p b (machine p b o rest) q (rest.dispatch q)

theorem Follows.step (steps : Follows p b inv rest) (goals : Constructor.AllGoals inv p b rest)
    (src : Sourced p q.ctrl) (valid : (spec inv p b).frame tag q) :
    OnReplies p b (machine p b o rest) q ((machine p b o rest).dispatch q) := by
  obtain ⟨apart,ready|pending⟩ := valid
  · cases made : make p b q with
    | some d =>
      have act : (machine p b o rest).dispatch q =
          .newCell d.cell (registered p b q d) := by simp [machine,driver,made]
      rw [act]
      obtain ⟨_,_,called,_⟩ := (prepared made).source
      exact fun _ => Passage.one (a := {}) (by rw [called.runs]; rfl)
    | none =>
      have h := goals tag q apart ready o
      rw [Constructor.Goals,made] at h
      have act : (machine p b o rest).dispatch q = rest.dispatch q := by
        simp only [machine,driver,made,fallback,h.1]
      rw [act]
      exact steps tag q apart ready src made h.1 o
  · obtain ⟨a,d,x,j,pos,made,pack,rfl,_⟩ := pending
    have ok := (scanned made pack pos).1
    simp only [machine,driver,exclusive (verified ok),fallback,ok,OnReplies,Tracked]
    obtain ⟨_,_,_,_,called,_⟩ := (verified ok).call
    exact Passage.one (a := {}) (by rw [called.runs]; rfl)

theorem Follows.fire (steps : Follows p b inv rest) (goals : Constructor.AllGoals inv p b rest)
    (ok : Suitable p h) (valid : before.valid (spec inv p b) tag)
    (src : lineage p before) (move : Tasks.Step (machine p b o rest) before after) :
    lineage p after ∧
    Tasks.Bound.remaining (purse h b) after < Tasks.Bound.remaining (purse h b) before := by
  cases move with
  | schedule active ran =>
    have item := valid.tasks.2 _ _ active
    simp only [lineage] at src
    have here := src.2 _ _ active
    have path := steps.step (o := o) goals here.2 item.2.2
    obtain ⟨_,path,ran⟩ := path.fire valid ran
    exact ⟨path.lineage src active ran,
      Tasks.Bound.fire active item.1.2 (Nat.succ_pos _) (path.spends ok here.2) ran⟩

#print axioms lineageStart
#print axioms Tracked.lineage
#print axioms Follows.step
#print axioms Follows.fire
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
