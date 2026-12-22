import RawProgress

/-! Runs include any finite cut. A switched event may be resumed with any
    next data answer. A return or failure cannot be resumed. -/
namespace Makoto.S1.Raw
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {C : Type} (cur : Cursor C) (p : Program) (b : Budget)

def run : Config C → List Advice → Status × Config C
  | s,[] => (.running,s)
  | s,a::xs =>
    let e := step cur p b a s
    if continuing e.status then run e.state xs else (e.status,e.state)

def finalView (x : Status × Config C) : Status × Config Block := (x.1,erase cur x.2)

theorem projects (s : Config C) (xs : List Advice) :
    finalView cur (run cur p b s xs) = run source p b (erase cur s) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    simp only [run,← simulation cur p b a s, observe]
    split
    · apply ih
    · rfl

theorem splice (s : Config C) (xs ys : List Advice) :
    run cur p b s (xs ++ ys) =
      let t := run cur p b s xs
      if continuing t.1 then run cur p b t.2 ys else t := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.cons_append,run]
    split
    · apply ih
    · rename_i halt
      simp

theorem bound (s : Config C) (xs : List Advice)
    (cut : continuing (run cur p b s xs).1 = true) :
    xs.length + rank b (run cur p b s xs).2 ≤ rank b s := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons a xs ih =>
    rw [run] at cut ⊢
    split at cut
    · rename_i go
      rw [if_pos go]
      simp only [List.length_cons]
      have := ih _ cut
      have := decreases cur p b a s go
      omega
    · rename_i halted
      exact (halted cut).elim

theorem completes (s : Config C) (xs : List Advice) (long : rank b s < xs.length) :
    continuing (run cur p b s xs).1 = false := by
  apply Bool.eq_false_iff.mpr
  intro unfinished
  have := bound cur p b s xs unfinished
  omega

/-- Branch choices represent data evaluation, the scheduler or an external
    call. A supplied finite cover is explicit. No empty choice set can pass. -/
structure Policy where
  choices : Config Block → List Advice
  post : Config Block → Bool

variable (π : Policy)

def check : Nat → Config Block → Bool
  | 0,_ => false
  | n+1,s =>
    let options := π.choices s
    !options.isEmpty && options.all fun a =>
      let e := step source p b a s
      if continuing e.status then check n e.state
      else decide (e.status = .returned) && π.post e.state

def permitted : Config C → List Advice → Prop
  | _,[] => True
  | s,a::xs =>
    let e := step cur p b a s
    a ∈ π.choices (erase cur s) ∧ (continuing e.status = true → permitted e.state xs)

def Returns (t : Status × Config C) := t.1 = .returned ∧ π.post (erase cur t.2) = true

def Supports (s : Config C) :=
  ∃ xs, permitted cur p b π s xs ∧ Returns cur π (run cur p b s xs)

theorem nonvacuous {n : Nat} {s : Config C} (ok : check p b π n (erase cur s) = true) :
    Supports cur p b π s := by
  induction n generalizing s with
  | zero => contradiction
  | succ n ih =>
    rw [check] at ok
    obtain ⟨enabled,all⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨a,mem⟩ := List.exists_mem_of_ne_nil _ (show π.choices (erase cur s) ≠ [] by
      simpa using enabled)
    have visit := List.all_eq_true.mp all a mem
    simp only [← simulation cur p b a s,observe] at visit
    split at visit <;> rename_i flow
    · obtain ⟨xs,allowed,success⟩ := ih visit
      exact ⟨a::xs,by simpa [permitted,flow] using And.intro mem allowed,
        by simpa [run,flow] using success⟩
    · refine ⟨[a],by simp [permitted,mem],?_⟩
      simpa [Returns,run,flow] using visit

theorem safe {n : Nat} {s : Config C} {xs : List Advice}
    (ok : check p b π n (erase cur s) = true) (legal : permitted cur p b π s xs) :
    Returns cur π (run cur p b s xs) ∨
      ((run cur p b s xs).1 = .running ∧ Supports cur p b π (run cur p b s xs).2) := by
  induction n generalizing s xs with
  | zero => contradiction
  | succ n ih =>
    cases xs with
    | nil => exact .inr ⟨rfl,nonvacuous cur p b π ok⟩
    | cons a xs =>
      rw [check] at ok
      rw [permitted] at legal
      have visit := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 a legal.1
      simp only [← simulation cur p b a s,observe] at visit
      split at visit <;> rename_i flow
      · rw [run,if_pos flow]
        exact ih visit (legal.2 flow)
      · left
        simpa [Returns,run,flow] using visit

theorem universal {n : Nat} {s : Config C} (ok : check p b π n (erase cur s) = true) :
    Supports cur p b π s ∧ ∀ xs, permitted cur p b π s xs →
      ∃ ys, permitted cur p b π s (xs ++ ys) ∧
        Returns cur π (run cur p b s (xs ++ ys)) := by
  refine ⟨nonvacuous cur p b π ok,?_⟩
  intro xs legal
  rcases safe cur p b π ok legal with success | ⟨openCut,ys,allowed,success⟩
  · exact ⟨[],by simpa using legal,by simpa using success⟩
  refine ⟨ys,?_,?_⟩
  · clear success ok
    induction xs generalizing s with
    | nil => exact allowed
    | cons a xs ih =>
      rw [permitted] at legal
      rw [List.cons_append,permitted]
      refine ⟨legal.1,fun go => ?_⟩
      rw [run,if_pos go] at allowed openCut
      exact ih (legal.2 go) openCut allowed
  · rw [splice]
    simpa [openCut,continuing] using success

#print axioms projects
#print axioms splice
#print axioms completes
#print axioms universal
end Makoto.S1.Raw
