import FrameLoops

/-! Every accepting history of the projected frame driver replays with
    the same verdict and the exact number of ticks, without an assumed
    bound on the number of free continuation transitions. -/
namespace NativeProof.Frames
open CoreExec RuntimeControl RuntimeTrace RuntimeFrame RuntimeMachine TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {p : Program} {steps depth n m used : Nat} {r : Return}
    {x y : State} {v : Value}

def ticks : State → Nat
  | .live count _ _ _ | .done count _ _ _ => count

theorem paid (ok : RuntimeEntry.step n steps = some m) :
    m ≤ steps ∧ steps - n = steps - m + 1 := by
  unfold RuntimeEntry.step at ok
  split at ok
  · cases ok
  · cases ok
    omega

theorem room (ok : RuntimeEntry.enter n depth = some (n+1)) :
    enter (depth-n) = some (depth-(n+1)) := by
  rw [← depth_complement,ok]
  rfl

theorem stays (go : Step p steps depth x y) (ok : ticks x ≤ steps) :
    ticks y ≤ steps := by
  cases go <;> first | exact ok | exact (paid (by assumption)).1

theorem within (run : Run p steps depth v used x) (ok : ticks x ≤ steps) : used ≤ steps := by
  induction run with
  | finish => exact ok
  | next go _ ih => exact ih (stays go ok)

theorem step (go : Step p steps depth x y) (post : realizes p steps depth r y) :
    realizes p steps depth r x := by
  cases go with
  | pop =>
    simp only [realizes,conts]
    exact empty post
  | update cost ran =>
    simp only [realizes,conts,(paid cost).2]
    exact cons (update ran post)
  | branch cost test =>
    simp only [realizes,conts,(paid cost).2]
    exact cons (branch test post)
  | loop cost =>
    simp only [realizes,conts,(paid cost).2]
    exact cons (enterLoop post)
  | top cost =>
    simp only [realizes,conts,(paid cost).2]
    exact top post
  | stop test =>
    simp only [realizes,conts,heads]
    exact .inl ⟨test,post⟩
  | again test =>
    simp only [realizes,conts,heads]
    exact .inr ⟨test,post⟩
  | body => exact post
  | call cost target inputs fits limit =>
    simp only [realizes,conts,(paid cost).2]
    exact cons (call target inputs fits (room limit) post)
  | ret cost value =>
    simp only [realizes,conts,(paid cost).2]
    exact cons (ret value post)
  | resume copy write =>
    simp only [realizes,callers]
    exact ⟨_,_,copy,write,post⟩

theorem complete (run : Run p steps depth v used x) :
    realizes p steps depth (fun w _ g => w = v ∧ g = steps-used) x := by
  induction run with
  | finish => exact ⟨rfl,rfl⟩
  | next go _ ih => exact step go ih

/-- Start from the parameter slots of a successfully admitted invocation. -/
def Entry (p : Program) (steps depth id : Nat) (args : List Value) (v : Value) (used : Nat) : Prop :=
  ∃ f, p id = some f ∧ RuntimeEntry.enter 0 depth = some 1 ∧
    args.length ≤ f.locals.length ∧ admitted f args = true ∧
    Run p steps depth v used (.live 0 [] (setup f.locals.length args) [.block f.body])

theorem simulate {id : Nat} {args : List Value} {answer : Bool}
    (started : Entry p steps depth id args (.flag answer) used)
    (height : Nat) (adequate : 2*steps + 1 ≤ height) :
    ∃ report, invoke p height depth steps id args none = some report ∧
      report.verdict = answer ∧ report.steps = used := by
  obtain ⟨f,found,started,fits,ok,run⟩ := started
  have bound := within run (Nat.zero_le _)
  have drives := complete run
  simp only [realizes,conts,callers,List.length_nil,Nat.sub_zero] at drives
  obtain ⟨receipt,ran,post⟩ := drives height adequate
  cases receipt with
  | normal t g proof => exact post.2.elim
  | returned v t g proof =>
    obtain ⟨_,rfl,rfl⟩ := post
    have inner : enter depth = some (depth-1) := room started
    simp [invoke,found,inner,fits,ok,ran,Nat.sub_sub_self bound]

end NativeProof.Frames
