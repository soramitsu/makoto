import HostProjectedEdgeTable

/-! A contract read must be in bounds at the point it is selected.
    Logical connectives and conditionals guard the same subexpressions
    as the ordered definedness generator. -/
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

def enabled : Spec → Bool
  | ⟨.Local _,_,_⟩ | ⟨.IntMin _,_,_⟩ | ⟨.IntMax _,_,_⟩ | ⟨.Bool _,_,_⟩ => true
  | ⟨.Int x,_,_⟩ => x.toInt?.isSome
  | ⟨.View a,_,_⟩ | ⟨.Lift a,_,_⟩ | ⟨.SeqLen a,_,_⟩ | ⟨.Not a,_,_⟩
  | ⟨.Neg a,_,_⟩ => enabled a
  | ⟨.Binary op a b,_,_⟩ => decide (op ≠ .Div ∧ op ≠ .Mod) && enabled a && enabled b
  | ⟨.If c a b,_,_⟩ => enabled c && enabled a && enabled b
  | ⟨.SeqIndex a b,_,_⟩ => enabled a && enabled b
  | _ => false

def selects (op : SpecBinOp) (a : Goal.Image) :=
  match op with
  | .And | .Implies => a.yes
  | .Or => ¬a.yes
  | _ => True

variable [Goal.Meaning]

def Safe (p : Schema.Program) (v : Goal.View) : Spec → Prop
  | ⟨.Local _,_,_⟩ | ⟨.IntMin _,_,_⟩ | ⟨.IntMax _,_,_⟩ | ⟨.Bool _,_,_⟩ => True
  | ⟨.Int x,_,_⟩ => x.toInt?.isSome = true
  | ⟨.View a,_,_⟩ | ⟨.Lift a,_,_⟩ | ⟨.SeqLen a,_,_⟩ | ⟨.Not a,_,_⟩
  | ⟨.Neg a,_,_⟩ => Safe p v a
  | ⟨.Binary op a b,_,_⟩ => op ≠ .Div ∧ op ≠ .Mod ∧ Safe p v a ∧
    (selects op (Goal.mean p v a) → Safe p v b)
  | ⟨.If c a b,_,_⟩ => Safe p v c ∧
    ((Goal.mean p v c).yes → Safe p v a) ∧ (¬ (Goal.mean p v c).yes → Safe p v b)
  | ⟨.SeqIndex a b,_,_⟩ => Safe p v a ∧ Safe p v b ∧ 0 ≤ (Goal.mean p v b).num ∧
    (Goal.mean p v b).num < ((Goal.mean p v a).children.length : Int)
  | _ => False

def Satisfied (p : Schema.Program) (ρ : Goal.Valuation) (ds : List Goal.Duty) :=
  ∀ d ∈ ds, (∀ x ∈ d.opened, Goal.Fit p false x.ty (ρ x.name)) →
    Edge.Satisfied p ρ d.facts → d.claim.holds p ρ

def Ready (p : Schema.Program) (ρ : Goal.Valuation) (S : Goal.Scope) :=
  (∀ x ∈ S.opened, Goal.Fit p false x.ty (ρ x.name)) ∧ Edge.Satisfied p ρ S.facts

theorem splitDuties {as bs : List Goal.Duty} (ok : Satisfied p ρ (as ++ bs)) :
    Satisfied p ρ as ∧ Satisfied p ρ bs :=
  ⟨fun _ mem => ok _ (List.mem_append_left _ mem),fun _ mem => ok _ (List.mem_append_right _ mem)⟩

theorem owed (base : Ready p ρ S) (ok : Satisfied p ρ (S.owe term)) : term.holds p ρ :=
  ok _ List.mem_cons_self base.1 base.2

theorem assume (base : Ready p ρ S) (yes : term.holds p ρ) : Ready p ρ (S.assume [term]) := by
  refine ⟨base.1,?_⟩
  intro t mem
  rcases List.mem_append.mp mem with old|new
  · exact base.2 _ old
  cases List.mem_singleton.mp new
  exact yes

theorem present (shown : Goal.Shows p ρ E v) (made : Goal.render p E true e = some term) :
    term.holds p ρ ↔ (Goal.mean p v e).yes := Goal.renders e shown made

#print axioms splitDuties
#print axioms owed
#print axioms assume
#print axioms present
end Makoto.S1.HostReserve.Projected.Duty
