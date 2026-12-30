import HostProjectedDutyVector

/-! A successful proof of the generated list gives safe reads of
    each requirement under exactly the preceding requirements. This
    does not need the caller to establish all clauses first. -/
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

def enter (p : Schema.Program) (f : Func) : Goal.Sym :=
  (Goal.start p f).getD (state f (lower f))

def emit (p : Schema.Program) (f : Func) : Option (List Goal.Obligation) := do
  let σ := enter p f
  let gs ← generate p (σ.env σ.cur) f.requires σ
  guard (gs.all fun ob => ob.closed p)
  return gs

theorem emitted (ok : emit p f = some gs) :
    generate p ((enter p f).env (enter p f).cur) f.requires (enter p f) = some gs ∧
    ∀ ob ∈ gs, ob.closed p = true := by
  simp only [emit,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,made,_,checked,rfl⟩ := ok
  exact ⟨made,List.all_eq_true.mp checked⟩

theorem common {hs : List Goal.Obligation} (ok : emit p f = some gs)
    (standard : Goal.start p f = some σ)
    (original : Goal.suppose p σ.cur none f.requires σ = some (hs,τ)) : hs = gs := by
  have generated := (emitted ok).1
  rw [enter,standard,Option.getD_some] at generated
  exact same original generated

def accepts (n : Nat) (gs : List Goal.Obligation) : Bool :=
  gs.all fun ob => Edge.prove n ob.hyps ob.claim

variable [Goal.Meaning]

theorem valid (ok : accepts n gs = true) : Valid p gs := by
  intro ob mem ρ _ h
  exact Edge.proved h (List.all_eq_true.mp ok ob mem)

theorem correct (ok : emit p f = some gs) (proved : Valid p gs)
    (good : Goal.Suits p f args) (small : Goal.Within p f args) :
    Ordered p (Edge.initial args) f.requires := by
  have initial : Entered p args (enter p f) := by
    unfold enter
    cases pass : Goal.start p f with
    | none => exact vector good
    | some σ => exact start pass good small
  obtain ⟨fit,facts,shown⟩ := initial
  exact ordered shown fit facts (emitted ok).1 proved

#print axioms emitted
#print axioms common
#print axioms valid
#print axioms correct
end Makoto.S1.HostReserve.Projected.Duty
