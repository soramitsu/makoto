import HostProjectedEdgeRender

/-! Each obligation carries the parent id, instruction site and
    direct child id. Keep original clause order, including duplicates.
    The same reader interprets the hypotheses and the child demands. -/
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

structure Question where
  caller : Nat
  site : Nat
  child : Nat
  claims : List Goal.Term
  deriving DecidableEq

def clauses (p : Schema.Program) (root g : Func) (env : Lengths.Origin) :=
  g.requires.mapM fun cl => render p (bindings root g.params.length env) cl.prop

def hypotheses (p : Schema.Program) (root : Func) := clauses p root root some

def obligation (root : Func) (facts : List Goal.Term) (q : Question) (t : Goal.Term) :
    Goal.Obligation := ⟨some q.site,.precondition,binders root,facts,t⟩

def goals (root : Func) (facts : List Goal.Term) (qs : List Question) :=
  qs.flatMap fun q => q.claims.map (obligation root facts q)

variable {facts claims : List Goal.Term} {qs : List Question} [Goal.Meaning]

def Satisfied (p : Schema.Program) (ρ : Goal.Valuation) (ts : List Goal.Term) :=
  ∀ t ∈ ts, t.holds p ρ

def AllGoals (p : Schema.Program) (root : Func) (facts : List Goal.Term) (qs : List Question) :=
  ∀ ob ∈ goals root facts qs, ob.Valid p

theorem applied (good : AllGoals p root facts qs)
    (ok : StaticVec.arguments p root args = some s) {q : Question} (mem : q ∈ qs)
    (pre : Satisfied p (valuation args) facts) : Satisfied p (valuation args) q.claims := by
  intro t inside
  have issued : obligation root facts q t ∈ goals root facts qs :=
    List.mem_flatMap.mpr ⟨q,mem,List.mem_map.mpr ⟨t,inside,rfl⟩⟩
  exact good _ issued (valuation args) (fit ok) pre

theorem exactClaims (ok : clauses p root g env = some claims) (held : Linked args vs env) :
    Satisfied p (valuation args) claims ↔
    ∀ cl ∈ g.requires, (Goal.mean p (initial vs) cl.prop).yes := by
  obtain ⟨len,each⟩ := Goal.mapsTo ok
  have agree := shows (p := p) (root := root) held g.params.length
  constructor
  · intro good cl mem
    obtain ⟨i,atSlot⟩ := List.mem_iff_getElem?.mp mem
    have lt : i < claims.length := len ▸ (List.getElem?_eq_some_iff.mp atSlot).choose
    exact (exactTerm agree (each i cl _ atSlot (List.getElem?_eq_getElem lt))).mp
      (good _ (List.getElem_mem lt))
  intro good term mem
  obtain ⟨i,atSlot⟩ := List.mem_iff_getElem?.mp mem
  have lt : i < g.requires.length := len ▸ (List.getElem?_eq_some_iff.mp atSlot).choose
  exact (exactTerm agree (each i _ term (List.getElem?_eq_getElem lt) atSlot)).mpr
    (good _ (List.getElem_mem lt))

theorem assumed (ok : hypotheses p root = some facts) (pre : Goal.Requires p root args) :
    Satisfied p (valuation args) facts := by
  have eq : Linked args args some := fun i j same => by cases same; rfl
  exact (exactClaims ok eq).mpr pre.2

#print axioms applied
#print axioms exactClaims
#print axioms assumed
end Makoto.S1.HostReserve.Projected.Edge
