import HostProjectedDutyCheck

/-! Require entry definedness of every executable body as well as
    each previously checked call and return. A body is checked on all
    admissible argument lists, including ones violating its contract. -/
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

def check (p : Schema.Program) (n i : Nat) : Bool :=
  (p.fns[i]?).any fun f => f.intrinsic.isNone && (emit p f).any (accepts n)

def verify (bytes : List UInt8) (depth n fuel : Nat) : Option Schema.Program := do
  let p ← Edge.verify bytes depth n fuel
  guard ((Post.bodies p).all (check p fuel))
  return p

def Defined (p : Schema.Program) (f : Func) : Prop :=
  f.intrinsic = none ∧ ∃ gs, emit p f = some gs ∧
    (∀ ob ∈ gs, ob.closed p = true) ∧
    ∀ [Goal.Meaning], Valid p gs ∧ ∀ vs, Goal.Suits p f vs → Goal.Within p f vs →
      Ordered p (Edge.initial vs) f.requires

theorem known (ok : verify bytes depth n r = some p) :
    Edge.verify bytes depth n r = some p ∧
    ∀ (i : Nat) (f : Func) code, p.fns[i]? = some f → f.body = some code → Defined p f := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,prev,_,all,rfl⟩ := ok
  refine ⟨prev,?_⟩
  intro i f code idx body
  have step := List.all_eq_true.mp all i (Post.selected idx body)
  simp only [check,idx,Option.any_some,Bool.and_eq_true,Option.isNone_iff_eq_none,
    Option.any_eq_true] at step
  obtain ⟨plain,gs,generated,yes⟩ := step
  refine ⟨plain,gs,generated,(emitted generated).2,?_⟩
  intro meaning
  exact ⟨valid yes,fun _ => correct generated (valid yes)⟩

theorem admitted [Goal.Meaning] {back : Calls.Targets} {looks : Calls.Loans}
    (defined : Defined p f)
    (loan : Calls.lend p (Calls.elems p f) s 0 f.params inputs = some (vs,looks,back,t))
    (typed : Edge.Typed p f vs) (pre : Goal.Requires p f vs) :
    Goal.Suits p f vs ∧ ∀ cl ∈ f.requires, Safe p (Edge.initial vs) cl.prop := by
  obtain ⟨count,live⟩ := Goal.lentLive loan
  have good : Goal.Suits p f vs :=
    ⟨count,fun i v decl val slot =>
      Static.complete (Static.fitsHas (typed i v decl val slot))
        (live v (List.mem_of_getElem? val)),live⟩
  obtain ⟨_,_,_,_,all⟩ := defined
  exact ⟨good,allSafe (all.2 vs good pre.1) pre.2⟩

#print axioms known
#print axioms admitted
end Makoto.S1.HostReserve.Projected.Duty
