import Std
/-!
Per-cell projection of straight-line register helpers. The lifetime of
one scratch cell spans model_init to model_fini. A reset cell has a
runtime representation but no usable operand until the producer writes it.
-/
namespace NiuePay.RegisterLife
set_option autoImplicit false

inductive State where
  | dead | allocated | reset | full
  deriving DecidableEq, BEq

inductive Event where
  | create | reset | store | read | replace | kill
  deriving DecidableEq, BEq

def step : State → Event → Option State
  | .dead, .create => some .allocated
  | .allocated, .reset | .full, .reset => some .reset
  | .reset, .store => some .full
  | .full, .read | .full, .replace => some .full
  | .full, .kill | .allocated, .kill => some .dead
  | _, _ => none

def walk : State → List Event → Option State
  | s, [] => some s
  | s, e::es => (step s e).bind (fun t => walk t es)

theorem append (s : State) (xs ys : List Event) :
    walk s (xs ++ ys) = (walk s xs).bind (fun t => walk t ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append,walk,ih,Option.bind_assoc]

def accepts (body : List Event) : Bool :=
  decide (walk .allocated body = some .full) && decide (walk .full body = some .full) &&
  body.all (fun e => e != .create && e != .kill)

def calls (owner : String) (body : List Event) (schedule : List String) :=
  schedule.flatMap fun f => if f == owner then body else []

def trace (owner : String) (body : List Event) (schedule : List String) : List Event :=
  [.create] ++ calls owner body schedule ++ [.kill]

def Safe (events : List Event) :=
  walk .dead events = some .dead ∧
    ∀ a e b, events = a ++ e :: b →
      ∃ s t, walk .dead a = some s ∧ step s e = some t ∧
        ((e = .read ∨ e = .replace) → s = .full) ∧
        (e = .reset → s = .allocated ∨ s = .full) ∧
        (e ≠ .create → s ≠ .dead) ∧ (e ≠ .kill → t ≠ .dead)

theorem prefixes {xs : List Event} (h : walk .dead xs = some .dead) : Safe xs := by
  refine ⟨h, ?_⟩
  rintro a e b rfl
  rw [append] at h
  cases ha : walk .dead a with
  | none => simp [ha] at h
  | some s =>
    simp only [ha,Option.bind_some,walk] at h
    cases hs : step s e with
    | none => simp [hs] at h
    | some t =>
      refine ⟨s,t,rfl,hs,?_⟩
      cases s <;> cases e <;> simp [step] at hs <;> subst t <;> simp

theorem schedule_safe (body : List Event) (valid : accepts body = true)
    (owner : String) (schedule : List String) : Safe (trace owner body schedule) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨fresh,again⟩,_⟩ := valid
  have finish (xs : List String) (s : State) (alive : s = .allocated ∨ s = .full) :
      walk s (calls owner body xs ++ [.kill]) = some .dead := by
    induction xs generalizing s with
    | nil => rcases alive with rfl | rfl <;> rfl
    | cons f xs ih =>
      simp only [calls,List.flatMap_cons,List.append_assoc]
      by_cases h : (f == owner) = true
      · rw [if_pos h, append]
        rcases alive with rfl | rfl
        · rw [fresh]
          exact ih _ (Or.inr rfl)
        · rw [again]
          exact ih _ (Or.inr rfl)
      · rw [if_neg h, List.nil_append]
        exact ih _ alive
  apply prefixes
  unfold trace
  rw [List.append_assoc]
  exact finish schedule .allocated (Or.inl rfl)

theorem all_cells (programs : List (List Event)) (pass : programs.all accepts = true) :
    ∀ body ∈ programs, ∀ owner schedule, Safe (trace owner body schedule) := by
  intro body h
  exact schedule_safe body (List.all_eq_true.mp pass body h)

#print axioms prefixes
#print axioms schedule_safe
#print axioms all_cells
end NiuePay.RegisterLife
