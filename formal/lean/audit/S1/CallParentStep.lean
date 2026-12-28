import CallParent
import DataGoalStack

/-! One suspended frame commutes with the ordinary call interpreter.
    A standalone return is handed to the caller using ordinary loan
    restoration and the caller's result destination. -/
namespace Makoto.S1.Raw.Full.Calls.Nest
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 4096

variable {p : Schema.Program} {s : State} {d : Change} {v : Value} {t : Store}
  {k : StmtKind} {o : Operand} (up : Parent)

def mapReply (p : Schema.Program) (up : Parent) (d : Change) : X Change :=
  match d.result with
  | none => .ok (change up d)
  | some x => answer p (join up d.data) d.data.live.store x

theorem returning (ran : answer p s t v = .ok d) :
    answer p (join up s) t v = mapReply p up d := by
  by_cases alone : s.saved = []
  · simp only [answer,alone,Except.ok.injEq] at ran
    subst d
    simp only [join,alone]
    rfl
  obtain ⟨none,done⟩ := answerMore up ran alone
  rw [mapReply,none]
  exact done

theorem performing (ran : perform p s k = .ok d) :
    perform p (join up s) k = mapReply p up d := by
  simp only [perform,bindOk,mustOk,reqOk] at ran
  obtain ⟨g,fn,_,ok,did⟩ := ran
  have index : p.fns[(join up s).live.fid]? = some g := fn
  have clear : ((touched k).all fun l => !(join up s).live.views.contains l) = true := ok
  simp only [perform,index,must,bind,Except.bind,clear,require,ite_true]
  split at did
  · obtain ⟨none,done⟩ := reaching up did
    rw [mapReply,none]
    exact done
  · rename_i arg
    cases arg with
    | none => exact returning up did
    | some a =>
      simp only [bindOk,mustOk,Prod.exists] at did
      obtain ⟨x,t,here,ran⟩ := did
      simp only [show (join up s).live.store = s.live.store from rfl,here]
      exact returning up ran
  · rename_i notCall notReturn
    simp only [bindOk,pureOk] at did
    obtain ⟨e,performed,rfl⟩ := did
    -- This structural lemma holds for every interpretation.
    letI : Goal.Meaning := ⟨fun _ _ => .unit,fun _ _ => True⟩
    have none := Goal.noResult' notReturn performed
    simp only [show (join up s).live.store = s.live.store from rfl,performed,mapReply,none]
    rfl

theorem branching (ran : branch s o = .ok d) :
    d.result = none ∧ branch (join up s) o = .ok (change up d) := by
  simp only [branch,bindOk,reqOk,pureOk] at ran
  obtain ⟨_,ok,e,ran,rfl⟩ := ran
  refine ⟨?_,?_⟩
  · simp only [Full.branch,bindOk,mustOk,Prod.exists] at ran
    obtain ⟨x,t,_,ran⟩ := ran
    split at ran <;> cases ran
    rfl
  · simp only [branch,bindOk,reqOk,pureOk]
    exact ⟨(),ok,e,ran,rfl⟩

def Valid (p : Schema.Program) (up : Parent) : Prop :=
  ((up.caller::up.saved).all fun a => match p.fns[a.fid]? with
    | some g => typed p g a.store
    | none => false) = true

theorem shaped (good : Valid p up) (before : shape p s = true) :
    shape p (join up s) = true := by
  let valid := fun a : Act => match p.fns[a.fid]? with
    | some g => typed p g a.store
    | none => false
  have preserved : ∀ xs, xs.all valid = true → (extend up xs).all valid = true := by
    intro xs
    induction xs with
    | nil => exact fun _ => good
    | cons a xs ih =>
      intro ok
      rw [extend,List.all_cons,Bool.and_eq_true]
      exact ⟨(Bool.and_eq_true_iff.mp ok).1,ih (Bool.and_eq_true_iff.mp ok).2⟩
  exact preserved s.acts before

end Makoto.S1.Raw.Full.Calls.Nest
