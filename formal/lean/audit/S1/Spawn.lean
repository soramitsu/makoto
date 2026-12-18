import Scheduled

/-! A parent spawns function 1, joins its worker on success, and returns
zero if allocation fails. The local variable holds the optional task id
before the join and the returned number afterwards. The worker's result
type carries the refinement v = 7. -/
namespace Makoto.S1.Spawn

open Stacks Tasks

abbrev Slot := Option Nat

-- A spawn can return any handle or none. A join has only the result
-- refinement. Neither operation uses facts about the scheduler.
private def transfer : Op Slot where
  run s r := ∃ t, r = .ok t ∧ (s.isSome = true → t = some 7)
  domain _ := True
  post s t := s.isSome = true → t = some 7
  valid := fun _ _ => ⟨⟨some 7, _, rfl, fun _ => rfl⟩, fun _ h => h⟩

private def answer : Code Slot Nat := .ret (fun s => s.getD 0)

private def branch : Code Slot Nat :=
  .branch Option.isSome (.seq (.act transfer) answer) (.ret (fun _ => 0))

private def parent : Function Slot Nat where
  body := .seq (.act transfer) branch
  pre := (· = none)
  post _ _ v := v = 0 ∨ v = 7
  total := true

private def worker : Function Slot Nat where
  body := .ret (fun _ => 7)
  pre := (· = none)
  post _ _ v := v = 7
  total := true

def program : Program Slot Nat where
  lookup i := if i = 0 then parent else worker
  order := measureOrder (fun _ => 0)

theorem goals : Forward.AllGoals program := by
  apply (Forward.exact _).mpr
  intro i s pre
  cases i with
  | succ _ => exact rfl
  | zero =>
    change s = none at pre
    subst s
    change wp program _ (.seq (.act transfer) branch) (returns parent none) none
    rw [wp, wp]
    refine ⟨trivial, fun t _ => ?_⟩
    rw [thenPost, branch, wp]
    refine ⟨fun hasId => ?_, fun _ => Or.inl rfl⟩
    rw [wp, wp]
    refine ⟨trivial, fun u post => ?_⟩
    rw [post hasId]
    exact Or.inr rfl

noncomputable def driver : Driver Slot Nat where
  issue op s := by
    classical
    exact if op = transfer then
      match s with
      | none => .spawn 1 none id
      | some j => .join j 1 some
    else if h : ∃ t, op.run s (.ok t) then .next h.choose
    else .fault ⟨0,0,"invalid-operation",1⟩
  cell _ _ := False
  wrap _ v _ := v
  worker tag v := tag = 1 → v = 7

theorem compatible : Compatible program driver := by
  constructor
  · rintro i v ⟨s,t,_,post⟩ rfl
    exact post
  · intro op s dom
    by_cases eq : op = transfer
    · subst op
      simp only [driver]
      cases s with
      | none => exact ⟨rfl,⟨none,rfl,by simp⟩, fun j => ⟨some j,rfl,by simp⟩⟩
      | some j => exact fun v rule => ⟨some v,rfl,fun _ => congrArg some (rule rfl)⟩
    · have ok := (op.valid s dom).1
      simp only [driver, if_neg eq, dif_pos ok]
      exact ok.choose_spec

-- Forgetting the refinement must disallow the join adapter, even though
-- the body of this particular worker always returns seven.
theorem unrefined_rejected :
    ¬ Compatible program { driver with worker := fun _ _ => True } := by
  intro h
  have issued := h.issue transfer (some 2) trivial
  simp only [driver] at issued
  obtain ⟨_,eq,hpost⟩ := issued 8 trivial
  cases eq
  have := hpost rfl
  contradiction

def outcome (v : Nat) := Exits program driver (start program 0 none) v

private theorem issue {r : Pool (Stack Slot Nat) Nat} {i t : Nat} {q : Stack Slot Nat}
    {a : Request Slot Nat} {out : State (Stack Slot Nat) Nat Fault}
    (scheduled : dispatch program driver q = a) (active : r.tasks.read i = some (.live t q))
    (fire : Fire (machine program driver) r i t a out) :
    Step (machine program driver) (.running r) out := by
  subst a
  exact .schedule active fire

private theorem spawn_request :
    dispatch program driver (.go none (.act transfer) (.rest branch .root)) =
      .spawn 2 (start program 1 none) (resume (.rest branch .root)) := by
  rw [dispatch]
  simp only [driver]
  rfl

private theorem join_request :
    dispatch program driver (.go (some 2) (.act transfer) (.rest answer .root)) =
      .join 2 2 (resume (.rest answer .root) ∘ some) := by
  rw [dispatch]
  simp only [driver]
  rfl

theorem refused : outcome 0 := by
  unfold outcome Exits
  refine prefix_step (.schedule (i := 1) (t := 0) (q := start program 0 none) rfl .next) ?_
  refine prefix_step (issue (i := 1) (t := 0) spawn_request rfl .spawnNo) ?_
  refine prefix_step (.schedule (i := 1) (t := 0)
    (q := .pop none .next (.rest branch .root)) rfl .next) ?_
  refine prefix_step (.schedule (i := 1) (t := 0) (q := .go none branch .root) rfl .next) ?_
  refine prefix_step (.schedule (i := 1) (t := 0)
    (q := .go none (.ret (fun _ => 0)) .root) rfl .next) ?_
  exact .step .refl (.schedule (i := 1) (t := 0) (q := .pop none (.ret 0) .root) rfl (.exit rfl))

theorem joined : outcome 7 := by
  unfold outcome Exits
  refine prefix_step (.schedule (i := 1) (t := 0) (q := start program 0 none) rfl .next) ?_
  refine prefix_step (issue (i := 1) (t := 0) spawn_request rfl .spawnYes) ?_
  refine prefix_step (.schedule (i := 1) (t := 0)
    (q := .pop (some 2) .next (.rest branch .root)) rfl .next) ?_
  refine prefix_step (.schedule (i := 1) (t := 0) (q := .go (some 2) branch .root) rfl .next) ?_
  refine prefix_step (.schedule (i := 1) (t := 0)
    (q := .go (some 2) (.seq (.act transfer) answer) .root) rfl .next) ?_
  -- Parent is now waiting at join. Dispatch the worker (task 2, tag 2).
  refine prefix_step (.schedule (i := 2) (t := 2) (q := start program 1 none) rfl .next) ?_
  refine prefix_step (.schedule (i := 2) (t := 2)
    (q := .pop none (.ret 7) .root) rfl (.finish (by decide))) ?_
  refine prefix_step (issue (i := 1) (t := 0) join_request rfl (.join (x := 7) rfl)) ?_
  refine prefix_step (.schedule (i := 1) (t := 0)
    (q := .pop (some 7) .next (.rest answer .root)) rfl .next) ?_
  refine prefix_step (.schedule (i := 1) (t := 0)
    (q := .go (some 7) answer .root) rfl .next) ?_
  exact .step .refl (.schedule (i := 1) (t := 0)
    (q := .pop (some 7) (.ret 7) .root) rfl (.exit rfl))

theorem outcomes (v : Nat) : outcome v ↔ v = 0 ∨ v = 7 := by
  constructor
  · intro h
    obtain ⟨_,post⟩ := Stacks.exit (id := 0) (s := none) goals compatible rfl h
    exact post
  · rintro (rfl | rfl)
    · exact refused
    · exact joined

theorem refusal_matters : ¬ ∀ v, outcome v → v = 7 :=
  fun h => by cases h 0 refused

end Makoto.S1.Spawn
