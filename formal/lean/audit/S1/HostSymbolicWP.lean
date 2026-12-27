import HostFixedWP
import HostBufferWP
import HostScalarWP

/-! One rule for all completed host calls accepted by the statement
    generator. The generator's successful expansion determines the
    response family. A continuation can use the common store model
    directly or inspect the specific scalar or buffer result. -/
namespace Makoto.S1.Raw.Full.HostQuestions
open Schema Goal HostLive
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f root : Func} {s out : Store} {σ τ : Sym}
  {entry : List (Option Term)} {site n : Nat} {vers : List Nat}
  {o : Out} {a : HostLive.Site} {ℓ : Nat → Nat} {ρ : Valuation} {obs : Machine.Obs}
  {k : StmtKind} {original : Option Func} {sp : Schema.Span} {w u : Effects.World}
  {C : Type} {cur : Raw.Cursor C} {c : Raw.Config C} {x next : C} {stack : Raw.Spine C}
  {m : Calls.State} {b : Raw.Budget} {fuel : Nat} {Q : Machine.Goal C} {r : Host.Reply}

/-- The three cases exhaust successful generation. This does not
    assert that every host declaration admits a symbolic expansion. -/
theorem symbolicCases
    (accepted : HostQuestions.stmt p f entry original ⟨k,site,sp⟩ n vers σ = some o)
    (prep : HostLive.prepare p f s k = some a) :
    ((HostDispatch.response a.op).2 = .absent ∧ a.slot = none) ∨
    regularWindow (HostDispatch.response a.op).2 = true ∨ a.op ∈ Fixed.operations := by
  have ready := HostLive.prepared prep
  obtain ⟨args,rfl,_⟩ := ready.arguments
  obtain ⟨g,fn,sig,_⟩ := ready.signature
  obtain ⟨_,ok⟩ := scalarGenerated fn sig accepted
  by_cases absent : (HostDispatch.response a.op).2 = .absent
  · exact .inl ⟨absent,noBuffer ready (scalarShape sig absent ok).1⟩
  right
  simp only [hostReply,HostDispatch.acceptsMetadata sig,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,_,ok⟩ := ok
  simp only [windowReply,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
  obtain ⟨_,_,_,_,_,_,_,_,rest⟩ := ok
  split at rest <;> try contradiction
  simp only [Option.bind_eq_some_iff,Prod.exists] at rest
  obtain ⟨_,_,_,_,_,_,rest⟩ := rest
  split at rest
  · simp only [Option.bind_eq_some_iff,Prod.exists] at rest
    obtain ⟨_,_,fixed,_⟩ := rest
    obtain ⟨_,_,_,_,_,_,_,incl,_⟩ := Fixed.expanded fixed
    exact .inr incl
  · simp only [Option.bind_eq_some_iff,Prod.exists] at rest
    obtain ⟨_,_,window,_⟩ := rest
    obtain ⟨_,_,_,_,_,_,_,_,_,_,ends,_⟩ := expanded window
    left
    generalize (HostDispatch.response a.op).2 = kind at ends ⊢
    cases kind <;> first | rfl | contradiction

variable [Meaning]

structure SymbolicResult (p : Schema.Program) (f : Func) (ℓ : Nat → Nat) (σ : Sym)
    (ρ : Valuation) (n : Nat) (a : HostLive.Site) (o : Out) (out : Store)
    (r : Host.Reply) (ρ' : Valuation) (τ : Sym) : Prop where
  next : o.next = some τ
  exits : o.exits = []
  low : τ.low (n+o.used) = true
  same : Agree n ρ ρ'
  model : Holds p f ℓ ρ' τ out
  status : out.locals[a.dst]? = some (number r.status .I64)
  width : τ.cur.length = σ.cur.length
  term : σ.cur.length = f.locals.length → ∃ v, τ.at a.dst = some v ∧ v.val p ρ' = .int r.status
  detail : (a.slot = none ∧ ρ' = assignStatus ρ n r.status ∧
    ScalarResult p f ℓ σ ρ n a o out r.status τ) ∨
    ∃ l, ρ' = withVersions ρ f n a.dst l (Host.applyReply a.call a.initial r) r.written ∧
      BufferResult p f ℓ σ ρ n a o out (Host.applyReply a.call a.initial r) r.written l τ

private theorem bufferResult {l : Nat}
    (result : BufferResult p f ℓ σ ρ n a o out (Host.applyReply a.call a.initial r) r.written l τ) :
    SymbolicResult p f ℓ σ ρ n a o out r
      (withVersions ρ f n a.dst l (Host.applyReply a.call a.initial r) r.written) τ := by
  refine ⟨result.next,result.exits,by rw [result.used]; exact result.low,result.same,result.model,
    result.status,result.width,?_,.inr ⟨l,rfl,result⟩⟩
  intro width
  obtain ⟨v,_,at',_,val,_⟩ := result.terms width
  exact ⟨v,at',val⟩

theorem symbolicStep
    (accepted : HostQuestions.stmt p f entry original ⟨k,site,sp⟩ n vers σ = some o)
    (prep : HostLive.prepare p f s k = some a)
    (agreement : a.op ∈ Fixed.operations → Fixed.Agrees p obs)
    (state : Holds p f ℓ ρ σ s)
    (done : HostLive.step p f k obs s w r = some (out,u)) :
    ∃ ρ' τ, SymbolicResult p f ℓ σ ρ n a o out r ρ' τ := by
  rcases symbolicCases accepted prep with ⟨absent,slot⟩ | regular | included
  · obtain ⟨τ,result⟩ := scalarStep accepted prep absent state done
    exact ⟨_,τ,result.next,result.exits,by rw [result.used]; exact result.low,result.same,
      result.model,result.slot,result.width,fun width => ⟨_,result.term width,versionValue ..⟩,
      .inl ⟨slot,rfl,result⟩⟩
  · obtain ⟨_,τ,result⟩ := bufferStep accepted prep regular state done
    exact ⟨_,τ,bufferResult result⟩
  · obtain ⟨_,τ,result⟩ := fixedStep accepted prep included (agreement included) state done
    exact ⟨_,τ,bufferResult result⟩

theorem symbolicPost
    (accepted : HostQuestions.stmt p f entry original ⟨k,site,sp⟩ n vers σ = some o)
    (prep : HostLive.prepare p f s k = some a)
    (agreement : a.op ∈ Fixed.operations → Fixed.Agrees p obs)
    (state : Holds p f ℓ ρ σ s)
    (post : HostLive.Post obs a s w out u) :
    ∃ r ρ' τ, HostLive.step p f k obs s w r = some (out,u) ∧
      SymbolicResult p f ℓ σ ρ n a o out r ρ' τ := by
  obtain ⟨r,done⟩ := (HostLive.exactStep prep).mpr post
  obtain ⟨ρ',τ,result⟩ := symbolicStep accepted prep agreement state done
  exact ⟨r,ρ',τ,done,result⟩

theorem symbolicWP
    (top : c.live.stack = .block x :: stack)
    (found : cur.fetch x = some (⟨k,site,sp⟩,next))
    (ok : Machine.check p m k = some (f,a))
    (typed : Calls.shape p m = true)
    (accepted : HostQuestions.stmt p f entry original ⟨k,site,sp⟩ n vers σ = some o)
    (agreement : a.op ∈ Fixed.operations → Fixed.Agrees p obs)
    (state : Holds p f ℓ ρ σ m.live.store) :
    Machine.WP cur p root obs b (fuel+1) c m w Q ↔
    c.ticks < b.steps ∧ ∀ out u, HostLive.Post obs a m.live.store w out u →
      ∀ r ρ' τ, HostLive.step p f k obs m.live.store w r = some (out,u) →
        SymbolicResult p f ℓ σ ρ n a o out r ρ' τ →
        Machine.WP cur p root obs b fuel (Machine.after c next stack) (Machine.put m out) u Q := by
  rw [Machine.wpHost top found ok typed]
  constructor
  · rintro ⟨room,later⟩
    exact ⟨room,fun out u post _ _ _ _ _ => later out u post⟩
  · rintro ⟨room,later⟩
    refine ⟨room,fun out u post => ?_⟩
    obtain ⟨r,ρ',τ,done,result⟩ := symbolicPost accepted (Machine.checked ok).2.1 agreement state post
    exact later out u post r ρ' τ done result

#print axioms symbolicCases
#print axioms symbolicStep
#print axioms symbolicPost
#print axioms symbolicWP
end Makoto.S1.Raw.Full.HostQuestions
