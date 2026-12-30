import HostMixedShutdownWorkerTerminalReturn

/-! The continuation always reaches the retirement site. A waiting
    listener receives the actual unpark call and pays one more tick. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Terminal
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

open WorkerTurn (Mem Config)
variable {p : Schema.Program} {b : Raw.Budget} {e : Continuous.Counter}
    {g : Func} {code : Raw.Block} {sp : Nat → Span} {old y : Int}
    {s : Store} {m : Mutex.Machine}

theorem Ready.first (r : Ready p b e g code sp y) :
    e.after.live.fid = 7 ∧ place Raw.machine e.after.live.stack = 53 := by
  have at53 : code[7]? = _ := r.site 3
  rw [r.live]
  exact ⟨rfl,by simp only [Raw.Full.place,Raw.machine,Raw.advance,at53];rfl⟩

theorem Ready.action (r : Ready p b e g code sp y) (law : Duration.ListenerRules p b m)
    (old : Int) :
    m.dispatch (resumed e old) =
      if (endAt p b (resumed e old)).isSome then .ret Raw.Full.unit else .fault .invalid := by
  have inside : Duration.InWorker (resumed e old) :=
    ⟨r.first.1,r.paid,r.held,r.left,r.right⟩
  have room := r.room
  have cost : spent Raw.machine b e.after = false := by
    rw [spent,r.live]
    simp [Nat.not_le_of_lt (by omega : e.after.ticks < b.steps)]
  have atSite : locate p b (resumed e old) = some .retire := by
    rw [locate,r.caller.fn]
    change find p g b (Raw.rank b e.after+1) 0 e.after (put e (fetched e old)) = _
    simp only [find,cost,r.first.1,r.first.2,beq_self_eq_true]
    rfl
  rw [law.later _ inside,Rounds.action,atSite]

private theorem leaf {h : Func} (yes : EchoClose.unpark h = true) : h.body = none := by
  unfold EchoClose.unpark at yes
  split at yes <;> try contradiction
  simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at yes
  exact yes.1.1.1.1.2

theorem Ready.post (r : Ready p b e g code sp 1) (valid : Raw.Data.inRange .U64 old = true) :
    Signal.posted p b (resumed e old) = some (next e code sp,put e (tested e old 1)) := by
  have one := r.choice valid
  have seen : Signal.recipient (put e (tested e old 1)) = true := by
    change (match readOperand (tested e old 1) (.Copy 3) with
      | some (.node (.number i .U64) [],_) => i == 1
      | _ => false) = true
    rw [(r.parent old).2]
    rfl
  have accepted := r.accepts
  simp only [EchoClose.accepts,Bool.and_eq_true,Option.any_eq_true] at accepted
  obtain ⟨h,idx,ok⟩ := accepted.1.2
  have fid : (resumed e old).ctrl.live.fid = 7 := r.first.1
  have site : place Raw.machine (resumed e old).ctrl.live.stack = 53 := r.first.2
  have owner : (store (resumed e old)).locals[3]? = some (number 1 .U64) := (r.parent old).1
  have ticks : (resumed e old).ctrl.ticks = e.after.ticks := rfl
  have fid' : (branch e code sp (decide ((1 : Int) ≠ 0))).live.fid = 7 := rfl
  have found : Signal.site (branch e code sp (decide ((1 : Int) ≠ 0))) = true := rfl
  have enough := r.room
  have room : e.after.ticks+4 ≤ b.steps := by omega
  simp only [Signal.posted,fid,site,owner,r.accepts,r.caller.fn,
    beq_self_eq_true,Bool.and_self,guard,ite_true,pure,Option.bind_eq_bind,Option.bind_some,
    one,fid',found,seen,idx,Option.any_some,ok,ticks]
  simp only [branch,EchoStart.cursor,show decide ((1 : Int) ≠ 0) = true by decide,
    EchoClose.taken,EchoClose.notify,Raw.step,Raw.dispatch,Raw.plan,Raw.machine,
    Raw.fetch,List.getElem?_cons_zero,Option.map_some,Raw.advance,Raw.act,
    Raw.invoke,idx,leaf ok,Bool.and_false,
    Bool.false_eq_true,ite_false,ite_true,Nat.not_lt_of_ge room,
    decide_eq_true room,beq_self_eq_true]
  rfl

#print axioms Ready.first
#print axioms Ready.action
#print axioms Ready.post

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Terminal
