import HostProjectedEdgeCheck

/-! Check the entire decoded table. Keep the caller result and
    the guarantees on invoked bodies together, under the same cost,
    decoded bytes, original argument contract and allocation oracle. -/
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

def check (p : Schema.Program) (n syntaxDepth i : Nat) : Bool :=
  (p.fns[i]?).any fun root => (emit p root i n).any fun (facts,qs) =>
    accepts root syntaxDepth facts qs

def verify (bytes : List UInt8) (depth n syntaxDepth : Nat) : Option Schema.Program := do
  let p ← Callee.verify bytes depth n syntaxDepth
  guard ((Post.bodies p).all (check p n syntaxDepth))
  return p

variable {syntaxDepth : Nat}

theorem package (ok : verify bytes depth n syntaxDepth = some p) :
    Raw.decodeAll bytes = some p ∧ (∀ q, Raw.Represents bytes q ↔ q = p) ∧
    (Post.bodies p).isEmpty = false ∧
    ∀ i f code, p.fns[i]? = some f → f.body = some code →
      ∃ r paths facts qs,
        Callee.packet bytes p depth n syntaxDepth i = some (f,r,paths) ∧
        emit p f i n = some (facts,qs) ∧
        (∀ ob ∈ goals f facts qs, ob.closed p = true) ∧
        ∀ [Goal.Meaning], AllGoals p f facts qs ∧ Post.AllGoals p f paths ∧
          Post.Correct bytes p f i r ∧ Every p f i code r qs := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,pass,_,all,rfl⟩ := ok
  obtain ⟨read,unique,nonempty,old⟩ := Callee.package pass
  refine ⟨read,unique,nonempty,?_⟩
  intro i f code idx body
  obtain ⟨r,paths,hit,post⟩ := old i f code idx body
  obtain ⟨_,⟨_,found,made⟩,_⟩ := Callee.certified read hit
  cases found.symm.trans body
  have step := List.all_eq_true.mp all i (Post.selected idx body)
  simp only [check,idx,Option.any_some,Option.any_eq_true,Prod.exists] at step
  obtain ⟨facts,qs,generated,yes⟩ := step
  refine ⟨r,paths,facts,qs,hit,generated,closed generated,?_⟩
  intro meaning
  exact ⟨valid yes,post.1,correct made generated post.1 (valid yes)⟩

#print axioms package
end Makoto.S1.HostReserve.Projected.Edge
