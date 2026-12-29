import HostMixedActions

/-! Two-way replay of all finite schedules. The transformation
    may rename stacks but cannot hide a fault, exit, or blocked pool. -/
namespace Makoto.S1.Tasks.Transport
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {Q P V F : Type} {m : Machine Q V F} {d : Machine P V F}
    {r : Pool Q V} {i t : Nat} {q : Q} {src dst : State Q V F}
    {z : State P V F} {a : Action Q V F} {f : Q → P}


variable [DecidableEq V]

theorem steps (h : Agrees f m d) :
    Step d (state f src) z ↔ ∃ dst, Step m src dst ∧ state f dst = z := by
  constructor
  · intro step
    cases src <;> cases step
    case schedule active fire =>
      obtain ⟨_,here,rfl⟩ := live.mp active
      rw [h.dispatch] at fire
      obtain ⟨_,ran,rfl⟩ := backward h fire
      exact ⟨_,.schedule here ran,rfl⟩
  rintro ⟨dst,step,rfl⟩
  cases step with
  | schedule active fire =>
    exact .schedule (live.mpr ⟨_,active,rfl⟩) (by rw [h.dispatch]; exact forward h fire)

theorem reached (h : Agrees f m d) :
    Reachable d (state f src) z ↔ ∃ dst, Reachable m src dst ∧ state f dst = z := by
  constructor
  · intro path
    induction path with
    | refl => exact ⟨_,.refl,rfl⟩
    | step _ go ih =>
      obtain ⟨_,trace,rfl⟩ := ih
      obtain ⟨_,fire,rfl⟩ := (steps h).mp go
      exact ⟨_,.step trace fire,rfl⟩
  rintro ⟨dst,path,rfl⟩
  induction path with
  | refl => exact .refl
  | step _ go ih => exact .step ih ((steps h).mpr ⟨_,go,rfl⟩)

theorem faults (h : Agrees f m d) (why : F) :
    Reachable d (state f src) (.fault why) ↔ Reachable m src (.fault why) := by
  rw [reached h]
  constructor
  · rintro ⟨u,path,same⟩
    cases u <;> cases same
    exact path
  exact fun path => ⟨_,path,rfl⟩

theorem exits (h : Agrees f m d) (x : V) :
    Reachable d (state f src) (.exit x) ↔ Reachable m src (.exit x) := by
  rw [reached h]
  constructor
  · rintro ⟨u,path,same⟩
    cases u <;> cases same
    exact path
  exact fun path => ⟨_,path,rfl⟩

theorem progress (h : Agrees f m d) :
    (∃ y, Step d (state f src) y) ↔ ∃ x, Step m src x := by
  constructor
  · rintro ⟨_,step⟩
    obtain ⟨_,go,_⟩ := (steps h).mp step
    exact ⟨_,go⟩
  rintro ⟨_,step⟩
  exact ⟨_,(steps h).mpr ⟨_,step,rfl⟩⟩

#print axioms steps
#print axioms reached
#print axioms faults
#print axioms exits
#print axioms progress
end Makoto.S1.Tasks.Transport
