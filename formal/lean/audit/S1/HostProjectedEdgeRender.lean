import HostProjectedEdgeEnv

/-! Reuse the standard contract renderer. The row reader also
    recognizes nested vector views, which the ordinary renderer
    excludes from its array and slice fragment. -/
namespace Makoto.S1.HostReserve.Projected.Edge
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t u : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {q : Schema.Place} {c : Config Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {site used : Nat} {loc : Schema.Span} {x y : Window} {inputs : List Arg}
    {ghosts : List Spec} {dst : Option Nat} {vs : List Full.Value} {st : Callee.Stack}
    {bytes : List UInt8} {code : Block} {paths : List Post.Path} {tgt : Config Window}
    {v w : Full.Value} {env nextEnv : Lengths.Origin} {stack : Spine Window}

variable {E : Goal.Env} {term hd : Goal.Term} {spec : Spec}
    {ρ : Goal.Valuation} {view : Goal.View} {xs : Rows.Steps}

def row (E : Goal.Env) : Rows.Steps → Goal.Term → Option Goal.Term
  | [],t => some t
  | (i,ty)::xs,t => do row E xs (.get ty t (← (E.cur[i]?).join))

def render (p : Schema.Program) (E : Goal.Env) (spec : Spec) : Option Goal.Term :=
  match Goal.render p E true spec with
  | some t => some t
  | none => do
    let (i,j,xs) ← Rows.parse spec
    let key ← (E.cur[i]?).join
    let base ← (E.cur[j]?).join
    return .bin .lt key (.len (← row E xs base))

variable [Goal.Meaning]

theorem reads (h : Goal.Shows p ρ E view) (hit : (E.cur[i]?).join = some term) :
    term.val p ρ = view.cur i := by
  cases found : E.cur[i]? with
  | none => rw [found] at hit; contradiction
  | some t => rw [found,Option.join_some] at hit; subst t; exact h.cur i term found

theorem walked (h : Goal.Shows p ρ E view) (ok : row E xs hd = some term) :
    term.val p ρ = Rows.walk p view.cur xs (hd.val p ρ) := by
  induction xs generalizing hd with
  | nil => cases ok; rfl
  | cons x xs ih =>
    obtain ⟨i,ty⟩ := x
    obtain ⟨key,atSlot,ran⟩ := Option.bind_eq_some_iff.mp ok
    rw [ih ran,Rows.walk,Goal.Term.valGet,reads h atSlot]

theorem exactTerm (h : Goal.Shows p ρ E view) (ok : render p E spec = some term) :
    term.holds p ρ ↔ (Goal.mean p view spec).yes := by
  unfold render at ok
  split at ok
  · rename_i std
    cases ok
    exact Goal.renders spec h std
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,_,_,test,_,key,_,base,_,sub,rfl⟩ := ok
  rw [Rows.denotes test,Goal.Term.holdsLt,Goal.Term.valLen,Goal.Image.numInt,
    walked h sub,reads h key,reads h base]

#print axioms reads
#print axioms walked
#print axioms exactTerm
end Makoto.S1.HostReserve.Projected.Edge
