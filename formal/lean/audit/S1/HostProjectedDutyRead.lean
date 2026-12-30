import HostProjectedDutyRows

/-! At a supported expression reuse each generated definedness
    obligation unchanged. A failed render can be handled only by the
    row reader, with a complete check of its selector chain. -/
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

def conditions (p : Schema.Program) (E : Goal.Env) (S : Goal.Scope) (e : Spec) :
    Option (List Goal.Duty) := do
  guard (enabled e)
  match Goal.defined p E S e with
  | some ds => some ds
  | none => do
    let (_,i,xs) ← Rows.parse e
    route E S xs (← (E.cur[i]?).join)

variable [Goal.Meaning]

theorem sound (shown : Goal.Shows p ρ E v) (ok : conditions p E S e = some ds)
    (holds : Satisfied p ρ ds) (ready : Ready p ρ S) : Safe p v e := by
  simp only [conditions,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
  obtain ⟨_,enabled,ok⟩ := ok
  split at ok
  · rename_i standard
    cases ok
    obtain ⟨⟨_,_⟩,hit,eq⟩ := Option.map_eq_some_iff.mp standard
    cases eq
    exact (interpreted shown enabled hit).2 holds ready
  simp only [Option.bind_eq_some_iff,Prod.exists] at ok
  obtain ⟨_,_,_,parsed,_,read,ran⟩ := ok
  have pass := guarded shown ran holds ready
  rw [Edge.reads shown read] at pass
  unfold Rows.parse at parsed
  split at parsed <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at parsed
  obtain ⟨_,key,_,_,prior,rfl,rfl,rfl⟩ := parsed
  rw [Safe]
  exact ⟨by decide,by decide,scalar key,fun _ => by rw [Safe]; exact safeRow prior pass⟩

def Ordered (p : Schema.Program) (v : Goal.View) : List Clause → Prop
  | [] => True
  | c::cs => Safe p v c.prop ∧ ((Goal.mean p v c.prop).yes → Ordered p v cs)

theorem allSafe (ok : Ordered p v cs) (holds : ∀ c ∈ cs, (Goal.mean p v c.prop).yes) :
    ∀ c ∈ cs, Safe p v c.prop := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [Ordered] at ok
    rw [List.forall_mem_cons] at holds ⊢
    exact ⟨ok.1,ih (ok.2 holds.1) holds.2⟩

#print axioms sound
#print axioms allSafe
end Makoto.S1.HostReserve.Projected.Duty
