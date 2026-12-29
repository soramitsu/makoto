import TaskSelection
import TaskChains

/-! A valid scheduler can always honor a chosen live task, consume an
    entry return, or follow a join to its live dependency. For finite
    schedules the concrete choices capture exactly the continuing runs. -/
namespace Makoto.S1.Tasks.Selection
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Rights
variable {Q V F : Type} [DecidableEq V] {R : RightsOf Q} {r u : Pool Q V}
    {s : Spec Q V} {root : Tag} {m : Machine Q V F} {i : TaskId}

def Possible (m : Machine Q V F) (r : Pool Q V) (i : TaskId) (s : Spec Q V) (root : Tag) :=
  (∃ c u, Permitted m r i c ∧ select m r i c = some u ∧
    Step m (.running r) (.running u) ∧ u.Valid s root) ∨
  (i = mainId ∧ ∃ t q v, r.tasks.read i = some (.live t q) ∧ m.dispatch q = .ret v ∧
    Step m (.running r) (.exit v) ∧ s.result root v)

theorem possible (goals : AllGoals m s) (valid : r.Valid s root) (ready : Enabled m r i) :
    Possible m r i s root := by
  obtain ⟨tag,q,out,active,fire⟩ := ready
  have step := Step.schedule active fire
  have ok := step.preserves goals (root := root) valid
  cases out with
  | running after =>
    obtain ⟨c,legal,run⟩ := selected_iff.mpr ⟨tag,q,active,fire⟩
    exact .inl ⟨c,after,legal,run,step,ok⟩
  | exit v =>
    generalize eq : m.dispatch q = a at fire
    cases fire with
    | exit entry => exact .inr ⟨entry,tag,q,v,active,eq,step,ok⟩
  | fault => exact False.elim ok

theorem progress (goals : AllGoals m s) (policy : Policy R m s)
    (responsive : Responsive m s) (valid : r.Valid s root) (good : Good R r) (live : Live r i) :
    Possible m r i s root ∨ ∃ j, Waits m r i j := by
  rcases ready_or_waits goals policy responsive valid good live with enabled | waits
  · exact .inl (possible goals valid enabled)
  · exact .inr waits

theorem follow {entry : Q} (goals : AllGoals m s) (policy : Policy R m s)
    (responsive : Responsive m s) (init : s.frame root entry) (empty : Rights.Empty R entry)
    (run : Reachable m (initial root entry) (.running r)) (live : Live r i) :
    Possible m r i s root ∨ ∃ j, Chain m r i j ∧ Possible m r j s root := by
  have valid := sound goals init _ run
  rcases dependency goals policy responsive init empty run live with enabled | ⟨j,chain,enabled⟩
  · exact .inl (possible goals valid enabled)
  · exact .inr ⟨j,chain,possible goals valid enabled⟩

abbrev Input (V : Type) := TaskId × Choice V

def replay (m : Machine Q V F) (r : Pool Q V) : List (Input V) → Option (Pool Q V)
  | [] => some r
  | (i,c)::xs => (select m r i c).bind fun t => replay m t xs

def Allowed (m : Machine Q V F) (r : Pool Q V) : List (Input V) → Prop
  | [] => True
  | (i,c)::xs => Permitted m r i c ∧ ∀ u, select m r i c = some u → Allowed m u xs

theorem run {xs : List (Input V)} (allowed : Allowed m r xs) (ok : replay m r xs = some u) :
    Reachable m (.running r) (.running u) := by
  suffices ∀ start, Reachable m start (.running r) → Reachable m start (.running u) from
    this _ .refl
  induction xs generalizing r with
  | nil =>
    cases Option.some.inj ok
    exact fun _ prefixRun => prefixRun
  | cons h xs ih =>
    obtain ⟨i,c⟩ := h
    intro start before
    cases chosen : select m r i c with
    | none => simp [replay,chosen] at ok
    | some t =>
      have step : Step m (.running r) (.running t) := step_iff.mpr ⟨i,c,allowed.1,chosen⟩
      apply ih (allowed.2 _ chosen) _ start (.step before step)
      simpa only [replay,chosen,Option.bind_some] using ok

private theorem extend {xs : List (Input V)} (allowed : Allowed m r xs)
    (ok : replay m r xs = some u) {v : Pool Q V} {c : Choice V}
    (permit : Permitted m u i c) (choose : select m u i c = some v) :
    Allowed m r (xs ++ [(i,c)]) ∧ replay m r (xs ++ [(i,c)]) = some v := by
  induction xs generalizing r with
  | nil =>
    cases Option.some.inj ok
    exact ⟨⟨permit,fun _ _ => trivial⟩,by simp [replay,choose]⟩
  | cons h xs ih =>
    obtain ⟨j,d⟩ := h
    cases chosen : select m r j d with
    | none => simp [replay,chosen] at ok
    | some t =>
      obtain ⟨tail,last⟩ := ih (allowed.2 _ chosen) (by simpa [replay,chosen] using ok)
      refine ⟨⟨allowed.1,?_⟩,by simp [replay,chosen,last]⟩
      intro v other
      rw [chosen] at other
      cases other
      exact tail

theorem reachable_iff :
    Reachable m (.running r) (.running u) ↔
      ∃ xs, Allowed m r xs ∧ replay m r xs = some u := by
  constructor
  · intro trace
    generalize endEq : State.running u = z at trace
    induction trace generalizing u with
    | refl =>
      cases endEq
      exact ⟨[],trivial,rfl⟩
    | @step before after prior step ih =>
      subst after
      cases step with
      | schedule active ran =>
        obtain ⟨xs,ok,before⟩ := ih rfl
        obtain ⟨c,permit,move⟩ := selected_iff.mpr ⟨_,_,active,ran⟩
        exact ⟨_,extend ok before permit move⟩
  · rintro ⟨_,ok,done⟩
    exact run ok done

#print axioms progress
#print axioms follow
#print axioms reachable_iff
end Makoto.S1.Tasks.Selection
