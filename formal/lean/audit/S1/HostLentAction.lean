import HostLentState

/-! At the host request the current call frame owns the exclusive
    buffer. Combine the actual reply with the original wrapper rows. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence.Lent
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {entry f g : Func} {b : Raw.Budget}
  {c : Raw.Config Window} {s out : Store} {vs : List Full.Value}
  {h : Wrapper.Head} {a : Site} {t : Host.State} {rows : List Obligation}
  {i j n d H : Nat} {obs : Machine.Obs} {input : Calls.Oracle} {w u : Effects.World}
  {I : Continue Window} {Q : Machine.Goal Window}
  {root : Origin} {slots : List Nat}

variable [Meaning] {l : Loan} {m : Calls.State}

omit [Meaning] in
private theorem ready (selected : selection p slots = true)
    (inv : Inv slots.contains root p b (l.begin j h) (l.data j s))
    (tag : Machine.marked p h.kind = true)
    (fresh : spent machine b (l.begin j h) = false) (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ g a, Machine.check p (l.data j s) h.kind = some (g,a) := by
  cases pass : Machine.check p (l.data j s) h.kind with
  | some pair => exact ⟨pair.1,pair.2,rfl⟩
  | none =>
    have progress := advance (f := root.fn) (closedCalls selected) inv fresh w rs
    have failed : effectAt machine (Machine.engine obs) p root.fn
        ⟨l.data j s,w,rs⟩ (l.begin j h).live.stack = .error .invalid := by
      change Machine.perform p ⟨l.data j s,w,rs⟩ h.kind = _
      simp only [Machine.perform,tag,if_true,pass]
    rw [failed] at progress
    simp [Checked,Static.Named] at progress

theorem request (selected : selection p slots = true) (idx : p.fns[j]? = some g)
    (body : g.body = some h.body) (tag : Machine.marked p h.kind = true)
    (away : g.params.length ≤ h.dst)
    (made : HostQuestions.walk p g none = some rows) (valid : Wrapper.AllGoals p rows)
    (agree : HostQuestions.Fixed.Agrees p obs)
    (inv : Inv slots.contains root p b (l.begin j h) (l.data j s))
    (early : l.tick+2 ≤ H) (keys : (l.back.map (·.1)).Nodup) (cont : Continues p g l I)
    (prep : Calls.prepare p g l.args = some s) (good : Static.Admissible p g l.args)
    (pre : Goal.Requires p g l.args)
    (fresh : spent machine b (l.begin j h) = false) (rs : Machine.Tape obs) :
    localGoal p b Q (live p j g h I H) (l.begin j h)
      (effectAt machine (Machine.engine obs) p entry ⟨l.data j s,w,rs⟩
        (l.begin j h).live.stack) := by
  obtain ⟨f,a,pass⟩ := ready selected inv tag fresh w rs
  obtain ⟨slot,prepared,_⟩ := Machine.checked pass
  change p.fns[j]? = some f at slot
  rw [idx] at slot
  cases slot
  have same : a.dst = h.dst := by
    obtain ⟨_,_,eq,_⟩ := Machine.called pass
    simp only [Wrapper.Head.kind,StmtKind.Call.injEq,Callee.Fn.injEq,Option.some.injEq] at eq
    exact eq.1.symm
  obtain ⟨out,u,done⟩ := Machine.admitted pass rs w
  have accurate := HostLive.safe prepared done
  have post := (exactStep prepared).mp ⟨_,done⟩
  have time : (l.begin j h).ticks < b.steps := by
    change decide (b.steps ≤ (l.begin j h).ticks) = false at fresh
    exact Nat.lt_of_not_le (of_decide_eq_false fresh)
  have next : Raw.step machine p b {} (l.begin j h) = ⟨.next,.running,l.next j h⟩ :=
    Machine.hostControl (x := ⟨h.body,0⟩) (i := h.first) (sp := h.atCall) rfl rfl pass time
  have ran : effectAt machine (Machine.engine obs) p entry ⟨l.data j s,w,rs⟩
      (l.begin j h).live.stack =
      .ok {data := ⟨Machine.put (l.data j s) out,u,Machine.tail rs⟩} :=
    Machine.host pass done
  have progress := advance (f := entry) (closedCalls selected) inv fresh w rs
  rw [ran] at progress ⊢
  have shape : Calls.shape p (l.data j out) = true := progress.1
  have typed := Goal.actTyped (S := l.data j out) shape idx
  obtain ⟨complete,spans⟩ := preserved prep (same.symm ▸ away) accurate.store typed
  have promised := Wrapper.walked made body valid (fun _ => agree) good pre prep prepared post
    accurate.store same
  simp only [localGoal,next]
  refine .inr ⟨l,early,keys,cont,.inr ⟨rfl,out,rfl,_,?_,complete,spans,promised⟩⟩
  rw [← same]
  simp [Full.readOperand,Full.load,Full.locate,Full.resolve,Full.get,accurate.store.status,
    accurate.store.statusLive,Full.numberFree,guard]

theorem step (selected : selection p slots = true) (idx : p.fns[j]? = some g)
    (body : g.body = some h.body) (tag : Machine.marked p h.kind = true)
    (away : g.params.length ≤ h.dst)
    (made : HostQuestions.walk p g none = some rows) (valid : Wrapper.AllGoals p rows)
    (agree : HostQuestions.Fixed.Agrees p obs)
    (inv : Inv slots.contains root p b c m) (here : Open p j g h I H c m)
    (fresh : spent machine b c = false) (rs : Machine.Tape obs) :
    localGoal p b Q (live p j g h I H) c
      (effectAt machine (Machine.engine obs) p entry ⟨m,w,rs⟩ c.live.stack) := by
  obtain ⟨l,early,keys,cont,⟨rfl,s,rfl,prep,good,pre⟩ | ⟨rfl,out,rfl,done⟩⟩ := here
  · exact request selected idx body tag away made valid agree inv early keys cont prep good pre fresh rs
  · exact close selected idx inv keys cont done fresh rs

#print axioms request
#print axioms step
end Makoto.S1.HostLive.StaticFlow.Sequence.Lent
