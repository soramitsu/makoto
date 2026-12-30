import HostProjectedDutyGenerate

/-! On the common domain the precondition generator returns the
    original ordered list, including all contexts of the definedness
    goals. A direct call also has the original demand list when the
    ordinary renderer accepts its substituted arguments. -/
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

variable {hs : List Goal.Obligation} {facts : List Goal.Term} {qs : List Edge.Question}

theorem same (old : Goal.suppose p σ.cur none cs σ = some (gs,τ))
    (new : generate p (σ.env σ.cur) cs σ = some hs) : gs = hs := by
  induction cs generalizing σ gs hs with
  | nil => cases old; cases new; rfl
  | cons c cs ih =>
    simp only [Goal.suppose,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists] at old
    obtain ⟨_,done,t,term,_,_,later,rfl,rfl⟩ := old
    simp only [generate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at new
    obtain ⟨_,checked,_,read,_,tail,rfl⟩ := new
    simp only [conditions,done,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.some.injEq] at checked
    obtain ⟨_,_,rfl⟩ := checked
    simp only [Edge.render,term,Option.some.injEq] at read
    cases read
    rw [ih (σ := σ.assume t) later tail]

theorem demands (ok : Goal.demands p E σ site cs = some gs) :
    ∃ ts, cs.mapM (fun cl => Edge.render p E cl.prop) = some ts ∧
      gs = ts.map (σ.raise site .precondition) := by
  induction cs generalizing gs with
  | nil => cases ok; exact ⟨[],rfl,rfl⟩
  | cons c cs ih =>
    simp only [Goal.demands,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,_,t,read,_,rest,rfl⟩ := ok
    obtain ⟨ts,hit,rfl⟩ := ih rest
    have same : Edge.render p E c.prop = some t := by simp [Edge.render,read]
    exact ⟨t::ts,by simp [List.mapM_cons,same,hit],rfl⟩

def state (root : Func) (facts : List Goal.Term) : Goal.Sym :=
  ⟨Edge.binders root,facts,(Edge.bindings root root.params.length some).cur⟩

theorem direct (top : c.live.stack = .block x :: stack)
    (found : machine.fetch x = some (⟨.Call dst (.Fn j) inputs ghosts,site,loc⟩,y))
    (idx : p.fns[j]? = some g) (body : g.body = some code)
    (made : Edge.ask p root c st = some qs)
    (old : Goal.demands p (Edge.bindings root g.params.length (Callee.supplied st.active inputs))
      (state root facts) site g.requires = some gs) :
    Edge.goals root facts qs = gs := by
  simp only [Edge.ask,top,found,idx,Option.bind_eq_bind,Option.bind_some,body,
    Option.isSome_some,if_true] at made
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at made
  obtain ⟨_,_,_,_,_,actual,rfl⟩ := made
  obtain ⟨_,hit,rfl⟩ := demands old
  cases actual.symm.trans hit
  simp [Edge.goals,Edge.obligation,state,Goal.Sym.raise]

#print axioms same
#print axioms demands
#print axioms direct
end Makoto.S1.HostReserve.Projected.Duty
