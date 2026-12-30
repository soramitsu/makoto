import HostTypedClockPrefixLimit

/-! A data step rejected for depth or spent ticks reaches the same
    resource fault under Network.tick. Empty driver fuel does not issue
    another command and is kept separate. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock.Prefix
open Schema HostLive Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {obs : Machine.Obs} {o : HostBox.Oracle} {p : Schema.Program} {f : Func}
    {b : Raw.Budget} {q z : Raw.Config Raw.Window} {s u : HostBox.Memory obs}
    {d : HostBox.Change obs} {k : StmtKind} {n site ticks : Nat}

private theorem switched {stmt : Stmt} (yes : switches (Network.decode p stmt) = true) :
    Raw.plan p {} stmt = .next ∨ Raw.plan p {} stmt = .switch := by
  cases kind : stmt.kind <;> try simp [Network.decode,kind,switches] at yes
  case Call dst target args ghosts =>
    cases target with
    | Fn i =>
      cases index : p.fns[i]? with
      | none => simp [index] at yes
      | some g =>
        cases body : g.body with
        | some => simp [index,body] at yes
        | none => simp [Raw.plan,kind,Raw.invoke,index,body]

private theorem noSwitchAtDepth (halt : (Raw.step Raw.machine p b {} q).status = .abort .depth) :
    switches (command Raw.machine p q) = false := by
  unfold command
  cases top : q.live.stack with
  | nil => rfl
  | cons k tail =>
    cases k with
    | loop => rfl
    | block code =>
      simp only
      cases found : Raw.machine.fetch code with
      | none => rfl
      | some pair =>
        obtain ⟨x,next⟩ := pair
        simp only [Option.map_some,Option.getD_some]
        cases yes : switches (Network.decode p x) with
        | false => rfl
        | true =>
          simp only [Raw.step,top,Raw.dispatch,found,Raw.fetch,Bool.and_false,
            Bool.false_eq_true,if_false] at halt
          split at halt
          · cases halt
          rcases switched yes with act|act <;> rw [act] at halt <;> cases halt

private theorem kept (b : Raw.Budget) (q : Raw.Config Raw.Window) (op : Raw.Op) :
    (Raw.act Raw.machine b q op).state.ticks = q.ticks := by
  cases op <;> simp only [Raw.act] <;> try rfl
  all_goals split <;> rfl

private theorem charged {a : Raw.Advice} {why : Raw.Trap}
    (bad : why = .steps ∨ why = .depth)
    (halt : (Raw.step Raw.machine p b a q).status = .abort why) :
    (Raw.step Raw.machine p b a q).state.ticks = q.ticks + 1 := by
  simp only [Raw.step] at halt ⊢
  cases top : q.live.stack with
  | nil => rw [top] at halt; rcases bad with rfl|rfl <;> cases halt
  | cons k tail =>
    rw [top] at halt
    cases k with
    | loop l phase first =>
      cases phase <;> simp only [Raw.dispatch,Raw.phaseStep] at halt ⊢
      case top => split <;> rfl
      all_goals rcases bad with rfl|rfl <;> (repeat' split at halt) <;> cases halt
    | block code =>
      simp only [Raw.dispatch,Raw.fetch] at halt ⊢
      split at halt <;> try contradiction
      split
      · rename_i wait; rw [if_pos wait] at halt; contradiction
      split
      · rfl
      exact kept ..

def Faulted (p : Schema.Program) (b : Raw.Budget) (q : Raw.Config Raw.Window)
    (ticks : Nat) (why : Raw.Trap) :=
  ∀ codes seed t,
    let y := tick Raw.machine p b codes (single seed t q) (encode Raw.Full.unit {})
    y.pool.stop = .fault why ∧ y.pool.spent = ticks ∧ y.pool.now = t.now ∧ y.pool.log = t.log

private theorem reports {why : Raw.Trap} (bad : why = .steps ∨ why = .depth)
    (halt : (Raw.step Raw.machine p b
      {switches := switches (command Raw.machine p q)} q).status = .abort why) :
    Faulted p b q (q.ticks + 1) why := by
  intro codes seed t
  let x := single seed t q
  let op := command Raw.machine p q
  let a := encode Raw.Full.unit {}
  let advice := advise x.pool a op
  have step : (Raw.step Raw.machine p b advice q).status = .abort why := halt
  have count := charged bad step
  let event := Raw.step Raw.machine p b advice q
  change (commit Raw.machine p codes x a op event).pool.stop = .fault why ∧
    (commit Raw.machine p codes x a op event).pool.spent = q.ticks + 1 ∧
    (commit Raw.machine p codes x a op event).pool.now = t.now ∧
    (commit Raw.machine p codes x a op event).pool.log = t.log
  simp only [commit,event,step,transit,count]
  exact ⟨trivial,trivial,rfl,rfl⟩

theorem Cause.faulted (why : Cause p f b o n q s site ticks) (room : 0 < n) :
    (spent Raw.machine b q = true ∧ Faulted p b q ticks .steps) ∨
    (q.saved.length + 1 = b.depth ∧ Faulted p b q ticks .depth) := by
  rcases why.2 with ⟨empty,_⟩|⟨_,rfl,_,reason⟩
  · omega
  rcases reason with ⟨full,_⟩ | ⟨_,_,_,_,full,depth⟩
  · exact .inl ⟨full,reports (.inl rfl) ((exhausted rfl).mp full)⟩
  · refine .inr ⟨full,reports (.inr rfl) ?_⟩
    rw [noSwitchAtDepth depth]
    exact depth

#print axioms Cause.faulted
end Makoto.S1.Cooperative.Network.Typed.Clock.Prefix
