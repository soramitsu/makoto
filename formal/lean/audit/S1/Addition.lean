import Instructions
import Generator
import Production

/- The projection accepted by Production.decode has exactly two
package-defined bodies. Index 5 is add and index 6 is main. The five
intrinsic declarations have no code and cannot be called here. -/
namespace Makoto.S1.Production

def entry (x y : Int) : Frame :=
  setSlot (setSlot (fun _ => none) 0 (some (.num .u32 x))) 1 (some (.num .u32 y))

def readArg (s : Frame) (i : Nat) :=
  match s i with
  | some (.scalar (.num .u32 n)) => n
  | _ => 0

def binding (p : Program) : Local :=
  .bind 2 (.binary .add (.copy p.lhs.toNat) (.copy p.rhs.toNat))

def store (s : Frame) (z : Int) := setSlot s 2 (some (.num .u32 z))

def addition (p : Program) : Function Frame Value where
  body := .seq (instruction ⟨5,0⟩ (binding p)) (returnSlot ⟨5,1⟩ 2)
  pre s := ∃ x y, s = entry x y ∧ Pre p x y
  post s t v := ∃ z, v = .num .u32 z ∧ t = store s z ∧ wf z ∧ Post (readArg s 0) (readArg s 1) z
  total := true

def program (p : Program) : S1.Program Frame Value where
  lookup i :=
    if i = 5 then addition p
    else if i = 6 then ⟨.ret (fun _ => .unit), (· = fun _ => none),
      fun old t v => t = old ∧ v = .unit, true⟩
    else ⟨.abort ⟨i,0,"invalid-entry",1⟩,fun _ => False,fun _ _ _ => False,true⟩
  order := measureOrder (fun _ => 0)

instance (x : Int) : Decidable (wf x) := by unfold wf; infer_instance

theorem instruction_eval (p : Program) (x y : Int) :
    execute ⟨5,0⟩ (entry x y) (binding p) =
      if wf (p.eval x y) then .ok (store (entry x y) (p.eval x y))
      else .error ⟨5,0,"overflow",1⟩ := by
  have calcStep : execute ⟨5,0⟩ (entry x y) (binding p) = (do
      let (v,t) ← (do
        let w ← checked ⟨5,0⟩ .u32 (p.eval x y)
        pure (Value.scalar w,entry x y))
      pure (setSlot t 2 (some v))) := by
    rcases p with ⟨l,r,n,_⟩
    cases l <;> cases r <;> rfl
  rw [calcStep, checked]
  by_cases h : wf (p.eval x y)
  · rw [if_pos (show Ty.u32.Fits _ from h), if_pos h]
    rfl
  · rw [if_neg (show ¬Ty.u32.Fits _ from h), if_neg h]
    rfl

/-- The rule implication is uniform over all choices of both operand
slots and every bound in the typed precondition. -/
theorem lift_goals (p : Program) (h : AllGoals p) : S1.AllGoals (program p) := by
  intro id s pre
  by_cases f : id = 5
  · subst id
    change (addition p).pre s at pre
    obtain ⟨x,y,rfl,hpre⟩ := pre
    have fits := h.1 x y hpre
    change wp _ _ (.seq (instruction ⟨5,0⟩ (binding p)) (returnSlot ⟨5,1⟩ 2))
      (returns (addition p) _) _
    rw [wp,wp_instruction,instruction_eval,if_pos fits]
    refine ⟨_,rfl,?_⟩
    rw [thenPost,returnSlot,wp]
    exact ⟨fun _ => ⟨_,rfl,rfl,fits,h.2 x y _ hpre rfl fits⟩, by intro he; contradiction⟩
  · by_cases main : id = 6
    · subst id
      exact ⟨rfl,rfl⟩
    · simp [program,f,main] at pre

theorem execute_ok (p : Program) (x y : Int) (fits : wf (p.eval x y)) :
    Run (program p) (addition p).body (entry x y) (store (entry x y) (p.eval x y))
      (.ret (.num .u32 (p.eval x y))) (True ∧ True) := by
  have h := (instruction_eval p x y).trans (if_pos fits)
  exact .seq (.act h) (.yes rfl .ret)

theorem execute_fault (p : Program) (x y : Int) (bad : ¬wf (p.eval x y)) :
    Run (program p) (addition p).body (entry x y) (entry x y)
      (.fault ⟨5,0,"overflow",1⟩) True := by
  have h := (instruction_eval p x y).trans (if_neg bad)
  exact .stop (.error h) (by simp)

/-- Here even the converse holds. A failing domain clause manifests
as the instruction's own fault, and the return has the actual sum. -/
theorem exact_goals (p : Program) : AllGoals p ↔ Correct (program p) := by
  refine ⟨fun h => sound (lift_goals p h),?_⟩
  intro ok
  constructor
  · intro x y pre
    apply Classical.byContradiction
    intro bad
    have impossible := ok.safe 5 (entry x y) ⟨x,y,rfl,pre⟩ _ _ _ (execute_fault p x y bad)
    simp at impossible
  · rintro x y z pre rfl fits
    have done := ok.safe 5 (entry x y) ⟨x,y,rfl,pre⟩ _ _ _ (execute_ok p x y fits)
    obtain ⟨_,h⟩ := done
    rcases h with no | ⟨v,eq,post⟩
    · contradiction
    cases eq
    change (addition p).post _ _ _ at post
    obtain ⟨n,eq,_,_,spec⟩ := post
    cases eq
    exact spec

/-- The raw ordered statements and the general forward generator have
different syntax. They impose equivalent conditions on this family. -/
theorem forward_iff (p : Program) :
    Valid (generate p) ↔ Forward.AllGoals (program p) :=
  ⟨fun h => (Forward.exact _).mpr (lift_goals p ((valid_iff p).mp h)),
   fun h => (valid_iff p).mpr ((exact_goals p).mpr (Forward.sound h))⟩

theorem generator_correct (p : Program) :
    Valid (generate p) ↔ Correct (program p) :=
  ⟨fun h => Forward.sound ((forward_iff p).mp h),
   fun h => (valid_iff p).mpr ((exact_goals p).mpr h)⟩

end Makoto.S1.Production
