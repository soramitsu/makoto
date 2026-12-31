import HostProjectedDutyRead

/-! Emit claims in clause order. Only after the current clause is
    safe to read and assumed true is its truth made available to check
    subsequent declarations. -/
namespace Makoto.S1.HostReserve.Projected.Duty
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t u : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {q : Schema.Place} {c : Config Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {site : Nat} {loc : Schema.Span} {x y : Window} {inputs : List Arg}
    {ghosts : List Spec} {dst : Option Nat} {vs : List Full.Value} {st : Callee.Stack}
    {bytes : List UInt8} {code : Block} {paths : List Post.Path} {tgt : Config Window}
    {E : Goal.Env} {S T : Goal.Scope} {ds : List Goal.Duty} {gs : List Goal.Obligation}
    {v : Goal.View} {ρ : Goal.Valuation} {e l h : Spec} {term : Goal.Term} {σ τ : Goal.Sym}
    {cs : List Clause} {view : Nat → Goal.Image} {env : Lengths.Origin} {stack : Spine Window}

def generate (p : Schema.Program) (E : Goal.Env) :
    List Clause → Goal.Sym → Option (List Goal.Obligation)
  | [],_ => some []
  | c::cs,σ => do
    let ds ← conditions p E σ.scope c.prop
    let t ← Edge.render p E c.prop
    let gs ← generate p E cs (σ.assume t)
    return σ.duties none ds ++ gs

variable [Goal.Meaning]

def Valid (p : Schema.Program) (gs : List Goal.Obligation) :=
  ∀ ob ∈ gs, ob.Valid p

def Fits (p : Schema.Program) (ρ : Goal.Valuation) (σ : Goal.Sym) :=
  ∀ x ∈ σ.binders, Goal.Fit p false x.ty (ρ x.name)

theorem used (fit : Fits p ρ σ) (ok : Valid p (σ.duties none ds)) :
    Satisfied p ρ ds := by
  intro d mem extra facts
  have seen : Goal.Obligation.mk none .specWf (σ.binders ++ d.opened) d.facts d.claim ∈
      σ.duties none ds :=
    List.mem_map.mpr ⟨d,mem,rfl⟩
  exact ok _ seen ρ (fun x atSlot => (List.mem_append.mp atSlot).elim (fit x) (extra x)) facts

theorem ordered (shown : Goal.Shows p ρ E v)
    (fit : Fits p ρ σ) (facts : Edge.Satisfied p ρ σ.facts)
    (ok : generate p E cs σ = some gs) (valid : Valid p gs) : Ordered p v cs := by
  induction cs generalizing σ gs with
  | nil => exact True.intro
  | cons c cs ih =>
    simp only [generate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨ds,conditions,term,read,gs,later,rfl⟩ := ok
    have ready : Ready p ρ σ.scope := ⟨by simp [Goal.Sym.scope],facts⟩
    have claims := used (ds := ds) fit (fun _ mem => valid _ (List.mem_append_left _ mem))
    rw [Ordered]
    refine ⟨sound shown conditions claims ready,fun yes => ?_⟩
    apply ih (σ := σ.assume term) fit _ later (fun _ mem => valid _ (List.mem_append_right _ mem))
    exact (assume ready ((Edge.exactTerm shown read).mpr yes)).2

#print axioms used
#print axioms ordered
end Makoto.S1.HostReserve.Projected.Duty
