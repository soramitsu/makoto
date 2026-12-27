import HostPendingHead

/-! Enter the observed arm and discharge its normal continuation through
    the actual guarded join. Returning arms have no normal successor. -/
namespace Makoto.S1.HostLive.StaticFlow.Wrapper
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {f : Func} {s : Store}
  {args : List Full.Value} {cond : Schema.Operand} {yes no tail : Block}
  {site : Nat} {sp : Schema.Span} {b : Bool} {R : Store → Prop}

theorem armJoin
    (left : Pending p f args (⟨.If cond yes no,site,sp⟩::tail) s R)
    (read : Full.readOperand s cond = some (Full.bit b,s)) :
    Pending p f args (if b then yes else no) s (fun t => Pending p f args tail t R) := by
  obtain ⟨entry,n,vers,σ,o,ρ,ℓ,step,good,model,base,done⟩ := left.headStep
  rw [HostQuestions.stmt] at step
  split at step <;> try contradiction
  rename_i old
  simp only [HostQuestions.action,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Static.guarded,Option.pure_def,Option.some.injEq] at step
  obtain ⟨t,known,_,copy,x,one,y,two,⟨next,k,vers'⟩,meet,rfl⟩ := step
  have ran : Full.branch s cond = .ok {data := s,advice := {condition := b}} := by
    rw [Full.branch,read]
    rfl
  obtain ⟨q,same,val⟩ := Goal.branched model.sim known copy ran
  have eq : b = q := by cases same; rfl
  subst q
  have low := Goal.operandLow old known
  have resume : ∀ τ, (if b then x.next else y.next) = some τ →
      ∀ a ρ', Agree n ρ ρ' → Holds p f ℓ ρ' τ a → Pending p f args tail a R := by
    intro τ reached a ρ' keep holds
    have actual := (Term.sameVal (p := p) low keep).symm.trans val
    have only : ∀ (mark : Nat) (arm : Arm), arm ∈
        x.next.toList.map (Arm.mk (t.eq .yes) mark) ++ y.next.toList.map (Arm.mk (t.eq .no) mark) →
        arm.test.holds p ρ' → arm = Arm.mk (t.eq (if b then .yes else .no)) mark τ := by
      intro mark arm member test
      rcases List.mem_append.mp member with member | member <;>
        simp only [List.mem_map,Option.mem_toList] at member <;>
        obtain ⟨υ,atArm,rfl⟩ := member
      · have lit := actual.symm.trans (yesHolds.mp test)
        cases b <;> cases lit
        simp only [if_true,atArm,Option.some.injEq] at reached
        cases reached
        rfl
      · have lit := actual.symm.trans (noHolds.mp test)
        cases b <;> cases lit
        simp only [Bool.false_eq_true,if_false,atArm,Option.some.injEq] at reached
        cases reached
        rfl
    obtain ⟨τ',ρ'',found,more,out⟩ := Goal.arrive meet
      (arm := Arm.mk (t.eq (if b then .yes else .no)) _ τ)
      (by
        refine List.mem_append.mpr ?_
        cases b
        · right; simp only [if_false,Bool.false_eq_true] at reached ⊢; simp [reached]
        · left; simp only [if_true] at reached ⊢; simp [reached])
      holds (factsMove old keep model.facts)
      (by rw [Term.holdsEq,actual]; cases b <;> rfl) (only _)
    exact done τ' found a ρ'' (keep.trans (more.less (by omega))) out
  cases b
  · refine ⟨_,_,_,_,_,_,_,two,good.right,model.learn (noHolds.mpr val),
      base.move .refl (Nat.le_add_right _ _),?_⟩
    exact fun τ reached a ρ' keep holds =>
      resume τ reached a ρ' (keep.less (Nat.le_add_right _ _)) holds
  · exact ⟨_,_,_,_,_,_,_,one,good.left,model.learn (yesHolds.mpr val),base,resume⟩

#print axioms armJoin
end Makoto.S1.HostLive.StaticFlow.Wrapper
