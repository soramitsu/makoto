import DataErasedMatchControl

/-! Erasure commutes with evaluation, including arbitrary callers,
    execution budgets and failure locations. This statement compares
    actual executions on the same program, with a projected cursor
    only in the designated blocks. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved
open Schema
set_option autoImplicit false
set_option maxHeartbeats 7100000
set_option maxRecDepth 8192

variable {S V E : Type} {m : Engine S V E} {p : Program} {f : Func}
    {c z : Config Window} {k l : Spine Window}

def Neutral (m : Engine S V E) : Prop :=
  ∀ p f s x, m.perform p f s (slotOf x).kind = m.perform p f s x.kind

theorem full : Neutral Full.engine :=
  fun p f s x => (stable p {} f s x).2.2.2.1

theorem touchedArms (o : Operand) (as : List SwitchArm) :
    Calls.touched (.Switch o (slotArms as)) = Calls.touched (.Switch o as) := by
  simp only [Calls.touched]
  induction as with
  | nil => rfl
  | cons a as ih =>
    cases a
    simp only [slotArms,List.flatMap_cons,List.append_right_inj] at ih ⊢
    exact ih

theorem calls : Neutral Calls.engine := by
  intro p f s x
  obtain ⟨kind,site,span⟩ := x
  cases kind <;> first | rfl | skip
  case Switch o as =>
    simp only [Calls.engine,slotOf,Calls.perform,touchedArms,Calls.inside,Full.perform,patterns]
  case Ghost g => cases g <;> rfl

theorem reply (neutral : Neutral m) (h : Chain k l) (p : Program) (f : Func) (s : S) :
    effectAt machine m p f s l = effectAt machine m p f s k ∧
      Full.place machine l = Full.place machine k := by
  cases h with
  | nil => exact ⟨rfl,rfl⟩
  | loop x ph _ _ | repeated x ph _ _ => cases ph <;> exact ⟨rfl,rfl⟩
  | @block w v _ _ cursor _ =>
    cases cursor with
    | same => exact ⟨rfl,rfl⟩
    | projected =>
      simp only [effectAt,Full.place,mapped]
      cases machine.fetch w with
      | none => exact ⟨rfl,rfl⟩
      | some pair =>
        obtain ⟨x,y⟩ := pair
        have site : (slotOf x).site = x.site := by
          obtain ⟨kind,site,span⟩ := x
          cases kind <;> first | rfl | skip
          case Ghost g => cases g <;> rfl
        simp only [Option.map_some,Option.getD_some,neutral p f s x,site,and_self]

theorem timing (h : Linked c z) (b : Budget) :
    spent machine b z = spent machine b c ∧ z.ticks = c.ticks ∧ Chain c.live.stack z.live.stack := by
  cases h with
  | link live _ =>
    cases live with
    | link stack =>
      refine ⟨?_,rfl,stack⟩
      cases stack with
      | nil => rfl
      | loop x ph _ _ | repeated x ph _ _ => cases ph <;> rfl
      | block cursor _ =>
        cases cursor with
        | same => rfl
        | projected => simp [spent,mapped]

inductive Transcript : Outcome Window S V E → Outcome Window S V E → Prop where
  | returned {c z s v choices history} (state : Linked c z) :
    Transcript (.success ⟨c,s,v,choices,history⟩) (.success ⟨z,s,v,choices,history⟩)
  | rejected (e i ticks) : Transcript (.rejected e i ticks) (.rejected e i ticks)

theorem before {x y : Outcome Window S V E} (h : Transcript x y) (d : Reply S V) :
    Transcript (x.before d) (y.before d) := by
  cases h with
  | returned state => exact .returned state
  | rejected => exact .rejected _ _ _

theorem paired (neutral : Neutral m) (h : Linked c z) (p : Program) (f : Func) (s : S)
    (b : Budget) (n : Nat) :
    Transcript (drive machine m p f b n c s) (drive machine m p f b n z s) := by
  induction n generalizing c z s with
  | zero =>
    obtain ⟨_,ticks,stack⟩ := timing h b
    simp only [drive,(reply neutral stack p f s).2,ticks]
    exact .rejected _ _ _
  | succ n ih =>
    obtain ⟨spent',ticks,stack⟩ := timing h b
    obtain ⟨eff,site⟩ := reply neutral stack p f s
    simp only [drive,spent',ticks,site,eff]
    split
    · exact .rejected _ _ _
    cases result : effectAt machine m p f s c.live.stack with
    | error => exact .rejected _ _ _
    | ok d =>
      dsimp only
      have linked := next h p b d.advice
      generalize step machine p b d.advice c = x at linked ⊢
      generalize step machine p b d.advice z = y at linked ⊢
      cases linked with
      | @link c' z' mark status state =>
        split
        · cases status <;> cases d.result <;> first
            | exact .rejected _ _ _
            | exact before (ih state _) d
            | dsimp only; split <;> first | exact .returned state | exact .rejected _ _ _
        · exact .rejected _ _ _

#print axioms full
#print axioms touchedArms
#print axioms calls
#print axioms reply
#print axioms timing
#print axioms paired
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved
