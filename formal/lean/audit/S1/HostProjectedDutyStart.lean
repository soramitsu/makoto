import HostProjectedDutySame

/-! Interpret the generated entry binders and shape hypotheses in
    the valuation of the actual parameter list, before a caller is asked
    to establish any of the preconditions. -/
namespace Makoto.S1.HostReserve.Projected.Duty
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
    {E : Goal.Env} {S T : Goal.Scope} {ds : List Goal.Duty} {gs : List Goal.Obligation}
    {v : Goal.View} {ρ : Goal.Valuation} {e l h : Spec} {term : Goal.Term} {σ τ : Goal.Sym}
    {cs : List Clause} {view : Nat → Goal.Image} {env : Lengths.Origin} {stack : Spine Window}

variable [Goal.Meaning]

def Entered (p : Schema.Program) (args : List Full.Value) (σ : Goal.Sym) :=
  Fits p (Edge.valuation args) σ ∧ Edge.Satisfied p (Edge.valuation args) σ.facts ∧
  Goal.Shows p (Edge.valuation args) (σ.env σ.cur) (Edge.initial args)

theorem start (ok : Goal.start p f = some σ) (good : Goal.Suits p f args)
    (small : Goal.Within p f args) : Entered p args σ := by
  have lookup : ∀ i (term : Goal.Term), σ.cur[i]? = some (some term) →
      term.val p (Edge.valuation args) = Goal.inputs args i := by
    intro i term atSlot
    obtain ⟨_,_,_,rfl⟩ := Goal.starting ok (by rw [atSlot]; rfl : (σ.cur[i]?).join = some term)
    rfl
  simp only [Goal.start,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨ws,shapes,rfl⟩ := ok
  have each : ∀ x ∈ Goal.params (f.locals.take f.params.length) 0,
      Goal.Fit p true x.ty (Edge.valuation args x.name) := by
    intro x inside
    obtain ⟨_,known⟩ := Goal.shapesAll shapes x inside
    obtain ⟨l,atSlot⟩ := List.mem_iff_getElem?.mp inside
    rw [Goal.paramsAt,List.getElem?_take] at atSlot
    split at atSlot <;> rename_i lt
    · obtain ⟨d,decl,eq⟩ := Option.map_eq_some_iff.mp atSlot
      simp only [Nat.zero_add] at eq
      subst x
      have bound : l < args.length := by rw [good.count]; exact lt
      have arg := List.getElem?_eq_getElem bound
      have has := good.typed l _ d arg decl
      have fit := Goal.fitting known (Static.widen has) (good.live _ (List.getElem_mem bound))
        (Goal.imageSees has) (fun t same => small l _ d t arg decl same)
      simpa [Edge.valuation,Goal.Var.name,Goal.inputs,arg] using fit
    simp at atSlot
  refine ⟨?_,?_,lookup,lookup,(fun _ no => nomatch no),(fun _ _ no => nomatch no)⟩
  · exact fun x inside => (each x inside).loose
  intro w inside
  obtain ⟨x,member,_,known,inside⟩ := Goal.shapesAt shapes w inside
  exact Goal.wfHolds (ρ := Edge.valuation args) known rfl (each x member) w inside

#print axioms start
end Makoto.S1.HostReserve.Projected.Duty
