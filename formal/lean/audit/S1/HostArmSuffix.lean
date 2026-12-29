import HostFlowGoals

/-! Keep the selected branch's obligations and learn the observed bit.
    This rule concerns entering an arm. Continuing after a fallthrough
    would additionally require the symbolic join. -/
namespace Makoto.S1.HostLive.StaticFlow.Wrapper
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {f : Func} {s : Store}
  {args : List Full.Value} {cond : Schema.Operand} {yes no tail : Block}
  {site : Nat} {sp : Schema.Span} {b : Bool}

theorem armRows
    (left : Suffix p f args (⟨.If cond yes no,site,sp⟩::tail) s)
    (read : Full.readOperand s cond = some (Full.bit b,s)) :
    Suffix p f args (if b then yes else no) s := by
  obtain ⟨entry,n,vers,σ,o,ρ,ℓ,gen,sound,model,base⟩ := left
  rw [HostQuestions.block] at gen
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at gen
  obtain ⟨first,step,next⟩ := gen
  have good : Sound p true first.goals := by
    cases eq : first.next <;> rw [eq] at next
    · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at next
      obtain ⟨_,_,rfl⟩ := next
      exact sound
    · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at next
      obtain ⟨_,_,rfl⟩ := next
      exact sound.left
  rw [HostQuestions.stmt] at step
  split at step <;> try contradiction
  simp only [HostQuestions.action,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Static.guarded,Option.pure_def,Option.some.injEq] at step
  obtain ⟨t,known,_,copy,x,one,y,two,⟨_,_,_⟩,_,rfl⟩ := step
  have ran : Full.branch s cond = .ok {data := s,advice := {condition := b}} := by
    rw [Full.branch,read]
    rfl
  obtain ⟨q,same,val⟩ := Goal.branched model.sim known copy ran
  have eq : b = q := by cases same; rfl
  subst q
  cases b
  · exact ⟨_,_,_,_,_,_,_,two,good.right,model.learn (noHolds.mpr val),
      base.move .refl (Nat.le_add_right _ _)⟩
  · exact ⟨_,_,_,_,_,_,_,one,good.left,model.learn (yesHolds.mpr val),base⟩

theorem armSuffix
    (left : Suffix p f args [⟨.If cond yes no,site,sp⟩] s)
    (read : Full.readOperand s cond = some (Full.bit b,s)) :
    Suffix p f args (if b then yes else no) s :=
  armRows left read

#print axioms armRows
#print axioms armSuffix
end Makoto.S1.HostLive.StaticFlow.Wrapper
