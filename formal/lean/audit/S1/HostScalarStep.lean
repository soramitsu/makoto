import HostScalarState
import HostScalarInputs

/-! A successful symbolic statement and an admitted concrete reply at
    the same Core call determine a model of the generated successor. -/
namespace Makoto.S1.Raw.Full.HostQuestions
open Schema Goal HostLive
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f g : Func} {s out : Store} {σ : Sym}
  {entry : List (Option Term)} {site n : Nat} {vers : List Nat} {args : List Arg}
  {o : Out} {a : HostLive.Site} {ℓ : Nat → Nat} {ρ : Valuation} {obs : Host.Observe Inputs}
  {k : StmtKind} {original : Option Func} {sp : Schema.Span}
  {r : Host.Reply} {w u : Effects.World}

theorem scalarGenerated (fn : p.fns[a.callee]? = some g)
    (sig : HostSignatures.accepts a.op g = true)
    (ok : HostQuestions.stmt p f entry original
      ⟨.Call (some a.dst) (.Fn a.callee) args [],site,sp⟩ n vers σ = some o) :
    σ.low n = true ∧ hostReply p f entry site n vers σ a.dst g args = some o := by
  have tag := (HostSignatures.bodyless sig).1
  have ret : g.ret = .Int .I64 := (HostSignatures.exactSignature sig).2.2.1
  rw [HostQuestions.stmt] at ok
  split at ok <;> try contradiction
  rename_i old
  refine ⟨old,?_⟩
  rw [HostQuestions.action] at ok
  cases original <;> simpa [dispatch,direct,fn,tag,ret,ThreadQuestions.supported] using ok

variable [Meaning]

/-- The valuation extends its old context. The generated local vector
    keeps its width, and a full-width vector recovers the exact status
    from the caller's destination, ready to feed the next statement. -/
structure ScalarResult (p : Schema.Program) (f : Func) (ℓ : Nat → Nat) (σ : Sym)
    (ρ : Valuation) (n : Nat) (a : HostLive.Site) (o : Out) (out : Store)
    (z : Int) (τ : Sym) : Prop where
  used : o.used = 2
  exits : o.exits = []
  next : o.next = some τ
  low : τ.low (n+2) = true
  same : Agree n ρ (assignStatus ρ n z)
  model : Holds p f ℓ (assignStatus ρ n z) τ out
  slot : out.locals[a.dst]? = some (number z .I64)
  width : τ.cur.length = σ.cur.length
  term : σ.cur.length = f.locals.length → τ.at a.dst = some (answer (n+1))


/-- No assumption about the value of a generated status clause is
    needed. For count-returning operations its bound is recovered from
    the incoming live arguments, including on negative status returns. -/
theorem scalarStep
    (accepted : HostQuestions.stmt p f entry original ⟨k,site,sp⟩ n vers σ = some o)
    (prep : HostLive.prepare p f s k = some a)
    (absent : (HostDispatch.response a.op).2 = .absent)
    (state : Holds p f ℓ ρ σ s)
    (done : HostLive.step p f k obs s w r = some (out,u)) :
    ∃ τ, ScalarResult p f ℓ σ ρ n a o out r.status τ := by
  have ready := HostLive.prepared prep
  obtain ⟨args,rfl,_⟩ := ready.arguments
  obtain ⟨g,fn,sig,_⟩ := ready.signature
  obtain ⟨old,ok⟩ := scalarGenerated fn sig accepted
  obtain ⟨empty,ts,range,names,read,clause,next,used,exits,low⟩ := scalarShape sig absent ok
  have safe := HostLive.safe prep done
  have facts := HostBuffers.hostFacts ((HostLive.completed prep).mp done).1
  have same := statusAgree ρ n r.status
  have sound : range.holds p (assignStatus ρ n r.status) := by
    apply scalarSound clause rfl facts (statusValue ..)
    intro count v pos
    have small := scalarLow old ready read count v pos
    rw [← Term.sameVal (p:=p) small same]
    exact scalarCount state.sim ready read count v pos
  obtain ⟨width,term⟩ := scalarSlot ready.destination σ n args names range
  exact ⟨_,used,exits,next,scalarLowNext old low,same,
    scalarState old state ready (noBuffer ready empty) safe.store safe.signed sound names args,
    safe.store.status,width,term⟩

#print axioms scalarStep
end Makoto.S1.Raw.Full.HostQuestions
