import HostTaskLevelReach

/-! A consumed non-return instruction pays for its continuation,
    including a transfer to a normal or folded callee. A pre-lock wait
    consumes no instruction and is deliberately excluded. -/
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

variable {w next : Window} {st : Stmt} {op : Raw.Op} {q u : Node obs}

theorem Invokes.after (h : Invokes p s.live.fid op)
    (noReturn : (Raw.act Raw.machine b s op).mark ≠ .ret) :
    let z := (Raw.act Raw.machine b s op).state
    z.ticks = s.ticks ∧ (s.live.fid = z.live.fid ∨ Chain p s.live.fid z.live.fid) := by
  cases op <;> simp only [Raw.act] at noReturn ⊢
  case ret => split at noReturn <;> exact (noReturn rfl).elim
  case jump => split <;> exact ⟨rfl,.inl rfl⟩
  case call =>
    split
    · exact ⟨rfl,.inl rfl⟩
    exact ⟨rfl,.inr h⟩
  all_goals first | exact ⟨rfl,.inl rfl⟩ | exact ⟨trivial,.inl trivial⟩

theorem Sourced.paidStep (src : Sourced p s) (stack : s.live.stack = .block w :: k)
    (read : Raw.machine.fetch w = some (st,next))
    (running : Raw.continuing (Raw.step Raw.machine p b a s).status = true)
    (consumed : (Raw.step Raw.machine p b a s).mark ≠ .wait)
    (noReturn : (Raw.step Raw.machine p b a s).mark ≠ .ret) :
    let z := (Raw.step Raw.machine p b a s).state
    s.ticks < b.steps ∧ z.ticks = s.ticks + 1 ∧
      (s.live.fid = z.live.fid ∨ Chain p s.live.fid z.live.fid) := by
  simp only [Raw.step,Raw.dispatch,stack,read,Raw.fetch] at running consumed noReturn ⊢
  split
  next wait =>
    rw [if_pos wait] at consumed
    exact (consumed rfl).elim
  next canGo =>
    rw [if_neg canGo] at running noReturn
    split
    next spent =>
      rw [if_pos spent] at running
      contradiction
    next room =>
      rw [if_neg room] at noReturn
      have enough : ¬ s.ticks + 1 > b.steps := room
      exact ⟨by omega,Invokes.after (src.invokes stack read) noReturn⟩

abbrev AlignedNode (q : Node obs) := procedure q = q.ctrl.live.fid

theorem Sourced.advance (src : Sourced p q.ctrl) (stack : q.ctrl.live.stack = .block w :: k)
    (read : Raw.machine.fetch w = some (st,next)) (before : AlignedNode q)
    (after : AlignedNode u) (atU : u.ctrl = (Raw.step Raw.machine p b a q.ctrl).state)
    (running : Raw.continuing (Raw.step Raw.machine p b a q.ctrl).status = true)
    (consumed : (Raw.step Raw.machine p b a q.ctrl).mark ≠ .wait)
    (noReturn : (Raw.step Raw.machine p b a q.ctrl).mark ≠ .ret) :
    Advance p b q u := by
  obtain ⟨room,tick,follows⟩ := src.paidStep stack read running consumed noReturn
  unfold Advance
  rw [before,after,atU,tick]
  exact ⟨room,Nat.lt_succ_self _,follows⟩

variable {args : List Schema.Operand} {dst site : Nat} {span : Span} {child : Node obs}

theorem Sourced.launch (src : Sourced p q.ctrl) (stack : q.ctrl.live.stack = .block w :: k)
    (read : Raw.machine.fetch w = some (⟨.Spawn dst (procedure child) args,site,span⟩,next))
    (before : AlignedNode q) (m : Driver obs)
    (resume : Option Tasks.TaskId → Node obs)
    (continues : ∀ j, AlignedNode (resume j) ∧ ∃ advice,
      (resume j).ctrl = (Raw.step Raw.machine p b advice q.ctrl).state ∧
      Raw.continuing (Raw.step Raw.machine p b advice q.ctrl).status = true) :
    moves p b m q (.spawn (procedure child) child resume) := by
  obtain ⟨f,found,hit⟩ := src.link (edge := ⟨.spawn,site,procedure child⟩)
    stack read (by simp [atSite])
  refine ⟨⟨f,site,before.symm ▸ found,hit⟩,?_⟩
  intro j
  obtain ⟨after,advice,eq,ok⟩ := continues j
  apply src.advance stack read before after eq ok
  all_goals
    simp [Raw.step,Raw.dispatch,stack,read,Raw.fetch,Raw.locking,Raw.plan]
    repeat' split
    all_goals intro bad; cases bad

#print axioms Invokes.after
#print axioms Sourced.paidStep
#print axioms Sourced.advance
#print axioms Sourced.launch
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
