import HostHeapCutoff

/-! Check both allocation branches once at the control bound.
    Policy evaluation does not observe unused allocator names.
    A required return also establishes safety below the bound. -/
namespace Makoto.S1.HostReserve.VC.Bound
open Schema Raw.Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

variable {C : Type} {obs : Obs} {p : Schema.Program} {f : Func}
  {b : Raw.Budget} {n m : Nat} {cur : Raw.Cursor C} {c : Raw.Config C}
  {s : HostBox.Memory obs} {o : Oracle} {extra : List Nat}

variable {a : Input} {post : Contract} {limit : Bool} {bs : List UInt8} {policy : Policy}

def once (bs : List UInt8) (a : Input) (obs : Obs) (limit : Bool) (policy : Policy) :=
  verify bs (atFuel a (threshold a.budget)) obs limit
    (fun p f c z v => policy p f c {z with stock := []} v)

theorem safety (ok : conditions p a obs limit post) : conditions p a obs true post := by
  obtain ⟨depth,f,c,store,idx,start,prepared,gen⟩ := ok
  refine ⟨depth,f,c,store,idx,start,prepared,every.mpr (fun oracle rs => ?_)⟩
  have good := every.mp gen oracle rs
  rw [fixed] at good ⊢
  cases result : drive Raw.machine (engine obs oracle) p f a.budget a.fuel c
      (attach (boot a f store) rs) with
  | rejected => rw [result] at good; exact ⟨good.1,rfl⟩
  | success => rw [result] at good; exact good

def verified (p : Schema.Program) (a : Input) (obs : Obs) (limit : Bool) (post : Contract) : Prop :=
  (∀ n, satisfies p (atFuel a n) obs true (visiblePost post)) ∧
    (limit = false → ∀ n, threshold a.budget ≤ n →
      satisfies p (atFuel a n) obs false (visiblePost post))

theorem exactCheck :
    conditions p (atFuel a (threshold a.budget)) obs limit (visiblePost post) ↔
      verified p a obs limit post := by
  constructor
  · intro ok
    refine ⟨fun n => cutoff.mp (safety ok) n (.inl rfl),?_⟩
    rintro rfl n high
    exact cutoff.mp ok n (.inr high)
  · intro ok
    cases limit with
    | false => exact functionIff.mpr (ok.2 rfl _ (Nat.le_refl _))
    | true => exact functionIff.mpr (ok.1 _)

theorem accepted (ok : once bs a obs limit policy = true) :
    ∃ p, (∀ q, Raw.Represents bs q ↔ q = p) ∧
      verified p a obs limit (fun p f => holds (policy p f)) := by
  obtain ⟨p,unique,good⟩ := sound ok
  exact ⟨p,unique,exactCheck.mp (functionIff.mpr good)⟩

#print axioms accepted
#print axioms exactCheck
end Makoto.S1.HostReserve.VC.Bound
