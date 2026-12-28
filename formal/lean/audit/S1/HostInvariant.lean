import HostConditionProof

/-! A single invariant removes the recursion fuel from the safety
    condition. It ranges over the complete control and data stacks
    and the host world. Progress and uniform termination are separate. -/
namespace Makoto.S1.HostLive.Machine.VC
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {C : Type} {obs : Obs} {p : Schema.Program} {f g : Func} {k : StmtKind}
  {m : Calls.State} {a : Site} {w u : Effects.World} {b : Raw.Budget} {n : Nat}
  {cur : Raw.Cursor C} {c : Raw.Config C} {Q : Machine.Goal C} {limit : Bool}

variable {I J : Continue C} {act : X Calls.Change}

theorem stronger (more : ∀ c m w, I c m w → J c m w)
    (ok : follow cur p b limit Q I c w act) : follow cur p b limit Q J c w act := by
  cases act with
  | error => exact ok
  | ok d =>
    simp only [follow] at ok ⊢
    cases st : (Raw.step cur p b d.advice c).status <;> cases result : d.result <;>
      simp only [st,result] at ok <;> first | exact ok | exact ⟨ok.1,more _ _ _ ok.2⟩

theorem mono (more : ∀ c m w, I c m w → J c m w)
    (ok : step cur p f obs b limit Q I c m w) : step cur p f obs b limit Q J c m w := by
  unfold step at ok ⊢
  cases used : spent cur b c <;> simp only [used,ite_true,Bool.false_eq_true,ite_false] at ok ⊢
  case true => exact ok
  cases tag : markedAt cur p c.live.stack <;> rw [tag] at ok
  · exact stronger more ok
  · rename_i op
    dsimp only at ok ⊢
    cases read : check p m op <;> rw [read] at ok
    · contradiction
    · rename_i pair
      obtain ⟨g,a⟩ := pair
      exact fun _ _ post => stronger more (ok _ _ post)

theorem combineFuel (family : Nat → Continue C)
    (ok : ∀ n, follow cur p b limit Q (family n) c w act) :
    follow cur p b limit Q (fun c m w => ∀ n, family n c m w) c w act := by
  cases act with
  | error => exact ok 0
  | ok d =>
    simp only [follow] at ok ⊢
    cases st : (Raw.step cur p b d.advice c).status <;> cases result : d.result <;>
      simp only [st,result] at ok <;> first | exact ok 0 | exact ⟨(ok 0).1,fun n => (ok n).2⟩

theorem closed (family : Nat → Continue C)
    (ok : ∀ n, step cur p f obs b limit Q (family n) c m w) :
    step cur p f obs b limit Q (fun c m w => ∀ n, family n c m w) c m w := by
  unfold step at ok ⊢
  cases used : spent cur b c <;> simp only [used,ite_true,Bool.false_eq_true,ite_false] at ok ⊢
  · cases tag : markedAt cur p c.live.stack <;> simp only [tag] at ok
    · exact combineFuel family ok
    · rename_i op
      dsimp only
      cases read : check p m op <;> simp only [read] at ok
      · exact ok 0
      · rename_i pair
        obtain ⟨g,a⟩ := pair
        exact fun _ _ post => combineFuel family (fun n => ok n _ _ post)
  · exact ok 0

def invariant (cur : Raw.Cursor C) (p : Schema.Program) (f : Func) (obs : Obs)
    (b : Raw.Budget) (Q : Machine.Goal C) (I : Continue C) :=
  ∀ c m w, I c m w → step cur p f obs b true Q I c m w

theorem invariantIff :
    (∃ I : Continue C, I c m w ∧ invariant cur p f obs b Q I) ↔
      ∀ n, all cur p f obs b true Q n c m w := by
  constructor
  · rintro ⟨I,init,inv⟩ n
    apply equivalent.mp
    induction n generalizing c m w with
    | zero => rfl
    | succ n ih => exact mono (fun _ _ _ at' => ih at') (inv _ _ _ init)
  · intro allFuel
    let family := generate cur p f obs b true Q
    refine ⟨fun c m w => ∀ n, family n c m w,fun n => equivalent.mpr (allFuel n),?_⟩
    intro c m w here
    exact closed family (fun n => here (n+1))

#print axioms invariantIff
end Makoto.S1.HostLive.Machine.VC
