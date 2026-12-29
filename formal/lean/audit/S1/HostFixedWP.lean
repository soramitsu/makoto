import HostFixedStep
import HostWP

/-! The continuation can reason about the observation equation
    on success and the permitted write window for every status. -/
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

theorem fixedPost
    (accepted : HostQuestions.stmt p f entry original ⟨k,site,sp⟩ n vers σ = some o)
    (prep : HostLive.prepare p f s k = some a)
    (included : a.op ∈ Fixed.operations)
    (agreement : Fixed.Agrees p obs)
    (state : Holds p f ℓ ρ σ s)
    (post : HostLive.Post obs a s w out u) :
    ∃ r l τ, HostLive.step p f k obs s w r = some (out,u) ∧
      BufferResult p f ℓ σ ρ n a o out (Host.applyReply a.call a.initial r) r.written l τ := by
  obtain ⟨r,done⟩ := (HostLive.exactStep prep).mpr post
  obtain ⟨l,τ,model⟩ := fixedStep accepted prep included agreement state done
  exact ⟨r,l,τ,done,model⟩

/-- The next cursor, live store, world and symbolic continuation all
    refer to the same completed call. The function at the top of the
    call stack may differ from the root function of the driver. -/
theorem fixedWP
    (top : c.live.stack = .block x :: stack)
    (found : cur.fetch x = some (⟨k,site,sp⟩,next))
    (ok : Machine.check p m k = some (f,a))
    (typed : Calls.shape p m = true)
    (accepted : HostQuestions.stmt p f entry original ⟨k,site,sp⟩ n vers σ = some o)
    (included : a.op ∈ Fixed.operations)
    (agreement : Fixed.Agrees p obs)
    (state : Holds p f ℓ ρ σ m.live.store) :
    Machine.WP cur p root obs b (fuel+1) c m w Q ↔
    c.ticks < b.steps ∧ ∀ out u, HostLive.Post obs a m.live.store w out u →
      ∀ r l τ, HostLive.step p f k obs m.live.store w r = some (out,u) →
        BufferResult p f ℓ σ ρ n a o out (Host.applyReply a.call a.initial r) r.written l τ →
        Machine.WP cur p root obs b fuel (Machine.after c next stack) (Machine.put m out) u Q := by
  rw [Machine.wpHost top found ok typed]
  constructor
  · rintro ⟨room,later⟩
    exact ⟨room,fun out u post _ _ _ _ _ => later out u post⟩
  · rintro ⟨room,later⟩
    refine ⟨room,fun out u post => ?_⟩
    obtain ⟨r,l,τ,done,result⟩ := fixedPost accepted (Machine.checked ok).2.1 included agreement state post
    exact later out u post r l τ done result

#print axioms fixedPost
#print axioms fixedWP
end Makoto.S1.Raw.Full.HostQuestions
