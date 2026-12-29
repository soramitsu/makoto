import HostScalarStep
import HostWP

/-! The ordinary host engine can pass a model of the generated
    successor to any continuation, for every permitted reply. -/
namespace Makoto.S1.Raw.Full.HostQuestions
open Schema Goal HostLive
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable [Meaning] {p : Schema.Program} {f root : Func} {s out : Store} {σ : Sym}
  {entry : List (Option Term)} {site n : Nat} {vers : List Nat}
  {o : Out} {a : HostLive.Site} {ℓ : Nat → Nat} {ρ : Valuation} {obs : Machine.Obs}
  {k : StmtKind} {original : Option Func} {sp : Schema.Span} {w u : Effects.World}
  {C : Type} {cur : Raw.Cursor C} {c : Raw.Config C} {x next : C} {stack : Raw.Spine C}
  {m : Calls.State} {b : Raw.Budget} {fuel : Nat} {Q : Machine.Goal C}

theorem scalarPost
    (accepted : HostQuestions.stmt p f entry original ⟨k,site,sp⟩ n vers σ = some o)
    (prep : HostLive.prepare p f s k = some a)
    (absent : (HostDispatch.response a.op).2 = .absent)
    (state : Holds p f ℓ ρ σ s)
    (post : HostLive.Post obs a s w out u) :
    ∃ z τ, ScalarResult p f ℓ σ ρ n a o out z τ := by
  obtain ⟨r,done⟩ := (HostLive.exactStep prep).mpr post
  exact ⟨r.status,scalarStep accepted prep absent state done⟩

/-- The next cursor, live store, world and symbolic continuation all
    refer to the same completed call. The function at the top of the
    call stack may differ from the root function of the driver. -/
theorem scalarWP
    (top : c.live.stack = .block x :: stack)
    (found : cur.fetch x = some (⟨k,site,sp⟩,next))
    (ok : Machine.check p m k = some (f,a))
    (typed : Calls.shape p m = true)
    (accepted : HostQuestions.stmt p f entry original ⟨k,site,sp⟩ n vers σ = some o)
    (absent : (HostDispatch.response a.op).2 = .absent)
    (state : Holds p f ℓ ρ σ m.live.store) :
    Machine.WP cur p root obs b (fuel+1) c m w Q ↔
    c.ticks < b.steps ∧ ∀ out u, HostLive.Post obs a m.live.store w out u →
      ∀ z τ, ScalarResult p f ℓ σ ρ n a o out z τ →
        Machine.WP cur p root obs b fuel (Machine.after c next stack) (Machine.put m out) u Q := by
  rw [Machine.wpHost top found ok typed]
  constructor
  · rintro ⟨room,later⟩
    exact ⟨room,fun out u post _ _ _ => later out u post⟩
  · rintro ⟨room,later⟩
    refine ⟨room,fun out u post => ?_⟩
    obtain ⟨z,τ,result⟩ := scalarPost accepted (Machine.checked ok).2.1 absent state post
    exact later out u post z τ result

#print axioms scalarPost
#print axioms scalarWP
end Makoto.S1.Raw.Full.HostQuestions
