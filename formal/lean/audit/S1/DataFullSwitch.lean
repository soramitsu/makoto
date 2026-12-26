import DataFullConserve

/-! The body entered after a branching statement. The value decides the arm,
    and the control machine runs that arm of the same statement. -/
namespace Makoto.S1.Raw.Full
open Schema
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {C : Type} {cur : Cursor C} {p : Program} {f : Func} {b : Budget}
variable {c : Config C} {x next : C} {k : Spine C} {s : Store} {d : Change}
variable {o : Operand} {arms : List SwitchArm} {yes no : Block} {site : Nat} {span : Span}

theorem quiet {v : Value} {j : Nat} {ps : List Part} (ok : pick (arms.map (·.pattern)) v 0 = some (j,ps)) :
    ∃ arm, arms[j]? = some arm ∧ accepts arm.pattern v = true ∧ parts arm.pattern v = some ps ∧
      ∀ e, e < j → ∃ prior, arms[e]? = some prior ∧ accepts prior.pattern v = false := by
  obtain ⟨i,pat,rfl,found,good,split,before⟩ := picked ok
  simp only [List.getElem?_map,Option.map_eq_some_iff] at found before
  obtain ⟨arm,here,rfl⟩ := found
  refine ⟨arm,by simpa using here,good,split,?_⟩
  intro e lt
  obtain ⟨_,⟨prior,there,rfl⟩,bad⟩ := before e (by omega)
  exact ⟨prior,there,bad⟩

/-- A `Switch` enters the first arm whose pattern accepts the scrutinee.
    Its parts are bound or retired before the body starts. -/
theorem entered (top : c.live.stack = .block x :: k)
    (found : cur.fetch x = some (⟨.Switch o arms,site,span⟩,next)) (left : c.ticks < b.steps)
    (ok : effectAt cur engine p f s c.live.stack = .ok d) :
    ∃ v t, ∃ j : Nat, ∃ arm : SwitchArm, ∃ ps, readOperand s o = some (v,t) ∧ arms[j]? = some arm ∧
      accepts arm.pattern v = true ∧
      (∀ e, e < j → ∃ prior : SwitchArm, arms[e]? = some prior ∧
        accepts prior.pattern v = false) ∧
      parts arm.pattern v = some ps ∧
      bindAll {t with retired := lost ps ++ t.retired} ps = some d.data ∧
      (step cur p b d.advice c).status = .running ∧
      (step cur p b d.advice c).state.live.stack =
        .block (cur.start arm.body) :: .block next :: k ∧
      (step cur p b d.advice c).state.ticks = c.ticks + 1 := by
  rw [top] at ok
  simp only [effectAt,found] at ok
  change select s o (arms.map (·.pattern)) = .ok d at ok
  simp only [select,bindOk,mustOk,Prod.exists,pureOk] at ok
  obtain ⟨v,t,read,j,ps,chosen,u,bound,rfl⟩ := ok
  obtain ⟨arm,here,good,split,before⟩ := quiet chosen
  have room : ¬ c.ticks + 1 > b.steps := by omega
  refine ⟨v,t,j,arm,ps,read,here,good,before,split,bound,?_⟩
  simp [step,top,dispatch,found,fetch,locking,room,plan,here,act,moving,Config.set]

/-- An `If` enters the branch named by its own Boolean. -/
theorem tested (top : c.live.stack = .block x :: k)
    (found : cur.fetch x = some (⟨.If o yes no,site,span⟩,next)) (left : c.ticks < b.steps)
    (ok : effectAt cur engine p f s c.live.stack = .ok d) :
    ∃ q, readOperand s o = some (bit q,d.data) ∧
      (step cur p b d.advice c).status = .running ∧
      (step cur p b d.advice c).state.live.stack =
        .block (cur.start (if q then yes else no)) :: .block next :: k ∧
      (step cur p b d.advice c).state.ticks = c.ticks + 1 := by
  rw [top] at ok
  simp only [effectAt,found] at ok
  change branch s o = .ok d at ok
  unfold branch at ok
  simp only [bindOk,mustOk] at ok
  obtain ⟨⟨v,t⟩,read,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i q u same
  cases same
  cases ok
  have room : ¬ c.ticks + 1 > b.steps := by omega
  refine ⟨q,read,?_⟩
  simp [step,top,dispatch,found,fetch,locking,room,plan,act,moving,Config.set]

#print axioms quiet
#print axioms entered
#print axioms tested
end Makoto.S1.Raw.Full
