import HostProjectedEdgeCarrier

/-! A variable in a call obligation names the original entry parameter.
    Its type comes from the entry declaration. Missing provenance gives
    an absent term, so the reader cannot use a guessed argument. -/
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

def valuation (args : List Full.Value) : Goal.Valuation
  | .free j _ => Goal.inputs args j
  | .bound _ => .unit

def binder (root : Func) (i : Nat) : Option Goal.Var := do
  let decl ← root.locals[i]?
  return ⟨i,← carrier decl.ty,.version i 0⟩

def binders (root : Func) := (List.range root.params.length).filterMap (binder root)

theorem fit (ok : StaticVec.arguments p root args = some s) :
    ∀ b ∈ binders root, Goal.Fit p false b.ty (valuation args b.name) := by
  intro b mem
  obtain ⟨i,lt,hit⟩ := List.mem_filterMap.mp mem
  simp only [binder,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at hit
  obtain ⟨d,slot,ty,read,rfl⟩ := hit
  obtain ⟨rfl,len,_,live,_,shape⟩ := Calls.prepared (StaticVec.unpack ok).1
  have bound : i < args.length := by rw [len]; exact List.mem_range.mp lt
  have val := List.getElem?_eq_getElem bound
  simp only [Full.typed,Bool.and_eq_true,Static.zipAll] at shape
  have has := Static.fitsHas (shape.2 i args[i] d
    (by simp only [List.getElem?_append_left bound,val]) slot)
  have complete := Static.complete has (live _ (List.getElem_mem bound))
  simpa [valuation,Goal.Var.name,Goal.inputs,val] using carried complete read

def bindings (root : Func) (arity : Nat) (env : Lengths.Origin) : Goal.Env :=
  let terms := (List.range arity).map fun i => do
    let j ← env i
    let v ← binder root j
    return Goal.Term.var v.name
  ⟨terms,terms,none,[]⟩

def initial (args : List Full.Value) : Goal.View :=
  ⟨Goal.inputs args,Goal.inputs args,.unit,fun _ => .unit⟩

def Linked (args vs : List Full.Value) (env : Lengths.Origin) :=
  ∀ i j, env i = some j → Goal.inputs vs i = Goal.inputs args j

theorem linked {back : Calls.Targets} {looks : Calls.Loans}
    (valid : Post.Valid args s env)
    (loan : Calls.lend p (Calls.elems p g) s 0 g.params inputs = some (vs,looks,back,t)) :
    Linked args vs (Callee.supplied env inputs) := by
  have held := (Callee.lent (pad := []) valid loan).2
  intro i j eq
  have slot : (vs[i]?).map Goal.image = some (Goal.inputs args j) := by
    simpa using held i j eq
  rw [Goal.inputs,slot,Option.getD_some]

theorem shows [Goal.Meaning] (ok : Linked args vs env) (arity : Nat) :
    Goal.Shows p (valuation args) (bindings root arity env) (initial vs) := by
  have lookup : ∀ i term, (bindings root arity env).cur[i]? = some (some term) →
      term.val p (valuation args) = Goal.inputs vs i := by
    intro i term found
    simp only [bindings,List.getElem?_map,Option.map_eq_some_iff] at found
    obtain ⟨l,read,found⟩ := found
    have atSlot : l = i := by
      obtain ⟨_,same⟩ := List.getElem?_eq_some_iff.mp read
      exact same.symm.trans (List.getElem_range ..)
    subst l
    simp only [Option.some.injEq,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def] at found
    obtain ⟨j,eq,_,hit,rfl⟩ := found
    simp only [binder,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at hit
    obtain ⟨_,_,_,_,rfl⟩ := hit
    exact (ok i j eq).symm
  exact ⟨lookup,lookup,(fun _ no => nomatch no),(fun _ _ no => nomatch no)⟩

#print axioms fit
#print axioms linked
#print axioms shows
end Makoto.S1.HostReserve.Projected.Edge
