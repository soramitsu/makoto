import HostFlowContracts

/-! In the absence of heap intrinsics and byte input, changing the
    remaining call depth or the input oracle leaves the live and saved
    activations unchanged until a call exhausts the available depth. -/
namespace Makoto.S1.HostLive.StaticFlow.Capacity
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def Same (m m' : Calls.State) : Prop := m.live = m'.live ∧ m.saved = m'.saved

variable {p : Schema.Program} {f : Func} {m m' : Calls.State}
  {obs : Machine.Obs} {d : Machine.Change obs} {w : Effects.World} {rs : Machine.Tape obs}
  {stack : Spine Window} {k : StmtKind}

private def Transfers (a b : X Calls.Change) : Prop :=
  ∀ d, a = .ok d → b = .error .limit ∨
    ∃ d', b = .ok d' ∧ d.advice = d'.advice ∧ d.result = d'.result ∧ Same d.data d'.data

private theorem bindSame {α : Type} {a : X α} {b c : α → X Calls.Change}
    (cont : ∀ x, Transfers (b x) (c x)) : Transfers (a >>= b) (a >>= c) := by
  cases a with
  | error e => intro d ok; contradiction
  | ok x => exact cont x

private theorem pureSame {a b : Calls.Change} (advice : a.advice = b.advice)
    (result : a.result = b.result) (same : Same a.data b.data) :
    Transfers (pure a) (pure b) := by
  intro d ran
  obtain rfl := pureOk.mp ran
  exact .inr ⟨_,rfl,advice,result,same⟩

private theorem callSame (same : Same m m') (dst : Option Nat) (i : Nat)
    (args : List Arg) (ghosts : List Spec) :
    Transfers (Calls.call p m dst i args ghosts) (Calls.call p m' dst i args ghosts) := by
  unfold Calls.call
  rw [same.1,same.2]
  apply bindSame
  intro g
  apply bindSame
  intro _
  apply bindSame
  rintro ⟨vs,looks,back,t⟩
  apply bindSame
  intro _
  cases h : decide (0 < m'.room) with
  | false => intro _ _; exact .inl rfl
  | true =>
    cases decide (0 < m.room) with
    | false => intro _ ok; contradiction
    | true => exact pureSame rfl rfl ⟨rfl,rfl⟩

private theorem answerSame (same : Same m m') (v : Full.Value) (t : Store) :
    Transfers (Calls.answer p m t v) (Calls.answer p m' t v) := by
  unfold Calls.answer
  rw [same.1,same.2]
  cases m'.saved with
  | nil => exact pureSame rfl rfl ⟨rfl,rfl⟩
  | cons up rest =>
    apply bindSame
    intro g
    apply bindSame
    rintro ⟨outs,r⟩
    apply bindSame
    intro _
    apply bindSame
    intro _
    exact pureSame rfl rfl ⟨rfl,rfl⟩

private theorem reachSame
    (quiet : (p.fns.all fun g => (Calls.opOf g).isNone && !Calls.byteDecl g) = true)
    (same : Same m m') (dst : Option Nat) (i : Nat) (args : List Arg) (ghosts : List Spec) :
    Transfers (Calls.reach p m dst i args ghosts) (Calls.reach p m' dst i args ghosts) := by
  unfold Calls.reach
  cases idx : p.fns[i]? with
  | none => intro _ ok; contradiction
  | some g =>
    have pureSlot := List.all_eq_true.mp quiet g (List.mem_of_getElem? idx)
    simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,Bool.not_eq_true'] at pureSlot
    simp only [must,bind,Except.bind,pureSlot.1]
    cases Calls.output g dst args ghosts with
    | none =>
      have no : Calls.readTarget g dst args ghosts = false := by simp [Calls.readTarget,pureSlot.2]
      simp only [no,Bool.false_eq_true,if_false]
      exact callSame same dst i args ghosts
    | some out =>
      simp only [Calls.emit,same.1]
      split
      · apply pureSame <;> first | rfl | exact same
      · intro _ ok; contradiction

private theorem performSame
    (quiet : (p.fns.all fun g => (Calls.opOf g).isNone && !Calls.byteDecl g) = true)
    (same : Same m m') (k : StmtKind) :
    Transfers (Calls.perform p m k) (Calls.perform p m' k) := by
  unfold Calls.perform
  rw [same.1]
  apply bindSame
  intro g
  apply bindSame
  intro _
  split
  · exact reachSame quiet same _ _ _ _
  · rename_i arg
    cases arg <;> apply bindSame <;> rintro ⟨v,t⟩ <;> exact answerSame same v t
  · apply bindSame
    intro out
    apply pureSame
    · rfl
    · rfl
    · exact ⟨rfl,same.2⟩

private theorem branchSame (same : Same m m') (cond : Schema.Operand) :
    Transfers (Calls.branch m cond) (Calls.branch m' cond) := by
  unfold Calls.branch
  rw [same.1]
  apply bindSame
  intro _
  apply bindSame
  intro _
  apply pureSame
  · rfl
  · rfl
  · exact ⟨rfl,same.2⟩

private def Follows (d : Machine.Change obs) (b : X (Machine.Change obs)) : Prop :=
  b = .error .limit ∨ ∃ d', b = .ok d' ∧ d.advice = d'.advice ∧ d.result = d'.result ∧
    d.data.world = d'.data.world ∧ d.data.tape = d'.data.tape ∧ Same d.data.calls d'.data.calls

private theorem ordinary {a b : X Calls.Change}
    (agree : Transfers a b) (ran : Machine.ordinary ⟨m,w,rs⟩ a = .ok d) :
    Follows d (Machine.ordinary ⟨m',w,rs⟩ b) := by
  cases a with
  | error _ => contradiction
  | ok x =>
    cases ran
    rcases agree x rfl with limit | ⟨y,rfl,advice,result,kept⟩
    · rw [limit]; exact .inl rfl
    · exact .inr ⟨_,rfl,advice,result,rfl,rfl,kept⟩

private theorem perform
    (quiet : (p.fns.all fun g => (Calls.opOf g).isNone && !Calls.byteDecl g) = true)
    (same : Same m m') (ran : Machine.perform p ⟨m,w,rs⟩ k = .ok d) :
    Follows d (Machine.perform p ⟨m',w,rs⟩ k) := by
  simp only [Machine.perform] at ran ⊢
  split at ran
  · rename_i marked
    rw [if_pos marked]
    have check : Machine.check p m k = Machine.check p m' k := by
      simp only [Machine.check,Machine.writable,same.1]
      rfl
    rw [check,same.1] at ran
    cases ready : Machine.check p m' k with
    | none => rw [ready] at ran; contradiction
    | some a =>
      obtain ⟨g,site⟩ := a
      obtain ⟨t,u,done⟩ := Machine.admitted ready rs w
      rw [ready] at ran
      simp only [done] at ran ⊢
      cases ran
      exact .inr ⟨_,rfl,rfl,rfl,rfl,rfl,by simp only [Same,Machine.put,same.1,same.2,and_self]⟩
  · rename_i notMarked
    rw [if_neg notMarked]
    exact ordinary (performSame quiet same k) ran

theorem effect
    (quiet : (p.fns.all fun g => (Calls.opOf g).isNone && !Calls.byteDecl g) = true)
    (same : Same m m')
    (ran : effectAt machine (Machine.engine obs) p f ⟨m,w,rs⟩ stack = .ok d) :
    effectAt machine (Machine.engine obs) p f ⟨m',w,rs⟩ stack = .error .limit ∨
    ∃ d', effectAt machine (Machine.engine obs) p f ⟨m',w,rs⟩ stack = .ok d' ∧
      d.advice = d'.advice ∧ d.result = d'.result ∧ d.data.world = d'.data.world ∧
      d.data.tape = d'.data.tape ∧ Same d.data.calls d'.data.calls := by
  cases stack with
  | nil => contradiction
  | cons x rest =>
    cases x with
    | block code =>
      rw [effectAt] at ran ⊢
      cases found : machine.fetch code with
      | none =>
        rw [found] at ran
        cases ran
        exact .inr ⟨_,rfl,rfl,rfl,rfl,rfl,same⟩
      | some pair =>
        obtain ⟨stmt,after⟩ := pair
        rw [found] at ran
        exact perform (k := stmt.kind) quiet same ran
    | loop l phase first =>
      cases phase <;> simp only [effectAt] at ran ⊢
      case head => exact ordinary (branchSame same l.cond) ran
      all_goals cases ran; exact .inr ⟨_,rfl,rfl,rfl,rfl,rfl,same⟩

#print axioms effect
end Makoto.S1.HostLive.StaticFlow.Capacity
